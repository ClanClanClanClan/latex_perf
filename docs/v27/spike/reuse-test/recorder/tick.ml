(* Where a recording starts and ends (RULES.md, "What is recorded"), and the tables needed to
   compare recordings: read from the store, never written to it. *)
module String = Stdlib.String module List = Stdlib.List module Int64 = Stdlib.Int64
open Values
let zi = Big_int_Z.int_of_big_int and z = Big_int_Z.big_int_of_int
let raw st b o = bget (hget st (z b)) (z o)
let num st b o = match raw st b o with Some (KInt n) -> zi n | _ -> min_int
let ptr st g = match raw st g 0 with Some (KPtr (b, o)) -> (zi b, zi o) | _ -> (-1, 0)
let half st b o hi = (* one half of a word cell; null when never written *)
  match raw st b o with
  | Some (KWord (bits, _)) ->
    let v = Z.to_int (Z.logand (Z.shift_right bits (if hi then 32 else 0)) (Z.of_string "0xffffffff")) in
    if v >= 1 lsl 31 then v - (1 lsl 32) else v
  | _ -> min_int

let env n = match Sys.getenv_opt n with Some s -> s | None -> ""
(* PS_RECORD: a file with one line per recording: LABEL LINE COLUMN LINE COLUMN (start, end) *)
let plan = ref (match env "PS_RECORD" with "" -> [] | f ->
  In_channel.with_open_bin f In_channel.input_all |> String.split_on_char '\n'
  |> List.filter (fun l -> l <> "")
  |> List.map (fun l -> Scanf.sscanf l "%s %d %d %d %d" (fun n a b c d -> (n, (a, b), (c, d)))))
let active = !plan <> []
let outdir = env "PS_RECORD_OUT"
let current = ref None
let save name s = Out_channel.with_open_bin (Filename.concat outdir name) (fun oc -> output_string oc s)

(* block numbers of the variables used here; the order of build/gen/ProgGlobals.v (checked by
   patch.py) *)
let g_line = G.line and g_cur = G.curinput and g_stack = G.inputstack and g_ip = G.inputptr
let null = -268435455

(* where the main file stands, if nothing pushed on top of it is left to read *)
let position st =
  let ip = num st g_ip 0 and (sb, so) = ptr st g_stack in
  let level i f = if i = ip then num st g_cur f else num st sb (so + 7 * i + f) in
  (* state 0 is a list of tokens; it is used up when its next token is null *)
  let rec go i = if i < 0 then None
    else if level i 0 = 0 then (if level i 3 = null then go (i - 1) else None)
    else if level i 1 = 1 then Some (num st g_line 0, level i 3 - level i 2) else None in
  go ip

let header st name pos (s : int * int) (e : int * int) =
  let b = Buffer.create 100000 in
  let p fmt = Printf.bprintf b fmt in
  p "recording %s\nplan %d %d %d %d\n" name (fst s) (snd s) (fst e) (snd e);
  p "start %d %d\nhp %d\nfp %d\nfsp %d\n" (fst pos) (snd pos) (zi st.hp) (zi st.fp) (zi st.fsp);
  List.iter (fun (n, g) -> let (bl, o) = ptr st g in if bl >= 0 then p "pointer %s %d %d %d\n" n g bl o) G.all;
  List.iter (fun (n, g) -> p "scalar %s %d\n" n (num st g 0)) G.scalars;
  (* the cells free at the start: the one-word list, then the ring of larger blocks *)
  let (mb, mo) = ptr st G.zmem in
  let q = ref (num st G.avail 0) and n = ref 0 in
  p "avail";
  while !q <> null && !n < 10_000_000 do p " %d" !q; q := half st mb (mo + !q) true; incr n done;
  p "\nrover";
  let r = num st G.rover 0 in let q = ref r and go = ref true in
  while !go do
    p " %d:%d" !q (half st mb (mo + !q) false); q := half st mb (mo + !q + 1) true; go := !q <> r done;
  p "\n"; Buffer.contents b

(* the main loop fetches a token (getxtoken); getxtoken asks getnext for the next one, again after
   each macro it has expanded. A look at the source from anywhere else is part of a command. *)
let callers = ref []                 (* the procedure, and whether a C function called it *)
let stop st pos =
  match !current with None -> () | Some (name, head) ->
    Rec.on := false; current := None;
    save (name ^ ".head") (head ^ Printf.sprintf "end %d %d\nhp1 %d\n" (fst pos) (snd pos) (zi st.hp));
    save (name ^ ".log") (Buffer.contents Rec.buf); Buffer.clear Rec.buf
let enter p st =
  if active then begin
    let p = zi p in
    if p = G.p_getnext && (match !callers with (x, _) :: (m, _) :: _ -> x = G.p_getxtoken && m = G.p_maincontrol | _ -> false) then begin
      match position st with None -> () | Some pos ->
        (match !current, !plan with
         | Some _, (_, _, e) :: rest when Stdlib.compare pos e >= 0 -> stop st pos; plan := rest
         | _ -> ());
        (match !current, !plan with
         | None, (n, s, e) :: rest when Stdlib.compare pos s >= 0 ->
           if Stdlib.compare pos e >= 0 then (save (n ^ ".missed") (Printf.sprintf "%d %d\n" (fst pos) (snd pos)); plan := rest)
           else begin
             current := Some (n, header st n pos s e); Rec.start (zi st.hp) (zi st.fsp) end
         | _ -> ())
    end;
    callers := (p, !Rec.in_c) :: !callers; Rec.in_c := false; Rec.enter (List.mem p G.hidden) p
  end
(* called with the frame block of the procedure that ends, before it is cleared *)
let leave st fb result = if active then begin
  let p, in_c = match !callers with x :: r -> callers := r; x | [] -> (-1, false) in
  let local o = num st (zi fb) o in
  Rec.leave (fun () -> match result with
    | Some off when p = G.p_getnode -> Rec.tag 'A'; Rec.sv (local (zi off)); Rec.uv (local 0)
    | Some off when p = G.p_getavail -> Rec.tag 'A'; Rec.sv (local (zi off)); Rec.uv 1
    | None when p = G.p_freenode -> Rec.tag 'F'; Rec.sv (local 0); Rec.uv (local 1)
    | None when p = G.p_flushlist -> Rec.tag 'F'; Rec.sv (local 0); Rec.uv 0
    | Some off when List.mem p G.hidden -> Rec.tag 'Z'; Rec.sv (local (zi off))
    | _ -> ());
  Rec.in_c := in_c end

let value m c () = match c with
  | KUndef -> Rec.tag 'u' | KNull -> Rec.tag 'n'
  | KInt n -> Rec.tag 'i'; Rec.sv (zi n)
  | KDbl f -> Rec.tag 'd'; Rec.str (Int64.to_string (Int64.bits_of_float (Obj.magic f : float)))
  | KPtr (b, o) -> Rec.tag 'p'; Rec.uv (Rec.canon (zi b)); Rec.sv (zi o)
  | KWord (_, set) when m land zi set = 0 -> Rec.tag 'u'   (* no byte of it was ever set: a copy of an unset word *)
  | KWord (bits, _) ->
    let keep = ref Z.zero in
    for i = 0 to 7 do if m land (1 lsl i) <> 0 then
      keep := Z.logor !keep (Z.logand bits (Z.shift_left (Z.of_int 255) (8 * i))) done;
    Rec.tag 'w'; Rec.str (Z.format "%x" !keep)
  | KFile h -> Rec.tag 'f'; Rec.uv (zi h)
  | KLoc _ -> Rec.tag 'l'
let mask boff nb = ((1 lsl zi nb) - 1) lsl zi boff
let read b o m c = if !Rec.on then
  if zi b = G.avail then (match c with KInt v -> Rec.avail (zi v) | _ -> ()) else Rec.read (zi b) (zi o) m (value m c)
let write b o m c = if !Rec.on then Rec.write (zi b) (zi o) m (value m c)
let cell_at st b o =
  match Values.cell_at st b o with Some c as r -> read b o 255 c; r | None -> None
let put_cell st b o c = write b o 255 c; Values.put_cell st b o c
let quietly f = let was = !Rec.on in Rec.on := false; let r = f () in Rec.on := was; r
let grow ob b n = if !Rec.on then Rec.grow (zi ob) (zi b) (zi n)
(* value: the value in a finished C function's answer *)
let ext value x call st =
  if not !Rec.on then call st else begin
    let was = !Rec.in_c in
    Rec.ext (zi x); Rec.in_c := true; let r = call st in Rec.in_c := was;
    (match value r with None -> () | Some v -> Rec.result (fun () -> match v with
      | VI (_, n) -> Rec.tag 'i'; Rec.sv (zi n)
      | VF f -> Rec.tag 'd'; Rec.str (Int64.to_string (Int64.bits_of_float (Obj.magic f : float)))
      | VP (b, o) -> Rec.tag 'p'; Rec.uv (Rec.canon (zi b)); Rec.sv (zi o)
      | VN -> Rec.tag 'n' | VFile h -> Rec.tag 'f'; Rec.uv (zi h) | VW _ -> Rec.tag 'l')); r end
let arm arms p = if !Rec.on then begin
  let rec go i = function [] -> i | a :: r -> if a == p then i else go (i + 1) r in Rec.arm (go 0 arms) end

(* at the end of the run: the names and strings that slot and string numbers stand for *)
let finish st =
  if active then begin
    (match !current with Some (n, _) -> save (n ^ ".unfinished") ""; Rec.on := false | None -> ());
    let b = Buffer.create (1 lsl 20) in
    let (hb, ho) = ptr st G.hash and (pb, po) = ptr st G.strpool and (tb, t) = ptr st G.strstart in
    let sp = num st G.strptr 0 in
    let text s = if s < 256 then Printf.sprintf "%02x" (max s 0) else begin
      let a = num st tb (t + s) and e = num st tb (t + s + 1) in
      if a < 0 || e < a || e - a > 100000 then "?" else
        String.concat "" (List.init (e - a) (fun i -> Printf.sprintf "%02x" (num st pb (po + a + i) land 255))) end in
    let top = num st G.eqtbtop 0 in
    for c = 514 to top do
      let s = half st hb (ho + c) true in if s > 0 && s < sp then Printf.bprintf b "name %d %s\n" c (text s) done;
    (* a font's number, name and size, and where its table starts in fontinfo *)
    let array g f = let (a, o) = ptr st g in num st a (o + f) in
    for f = 0 to num st G.fontptr 0 do
      Printf.bprintf b "font %d %s %d %d\n" f (text (array G.fontname f)) (array G.fontsize f)
        (array G.charbase f + array G.fontbc f) done;
    Printf.bprintf b "left %d\n" (List.length !plan);
    save "names" (Buffer.contents b) end

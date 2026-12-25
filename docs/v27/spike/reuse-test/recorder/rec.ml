(* The reuse test's log (RULES.md): which cells a command reads, in which order, and how its
   tests come out. compare.py reads it. Nothing here changes what the program computes. *)
module String = Stdlib.String module List = Stdlib.List module Int64 = Stdlib.Int64
let on = ref false
let buf = Buffer.create (1 lsl 20)
(* per cell of the store: the bytes already read or written since the recording began (their
   value no longer comes from before it) *)
let seen : (int, int) Hashtbl.t = Hashtbl.create 65536
let hp0 = ref 0 and fsp0 = ref 0
let frame_base = 524288
let tag c = Buffer.add_char buf c
let rec uv n = if n < 128 then Buffer.add_char buf (Char.unsafe_chr n)
  else (Buffer.add_char buf (Char.unsafe_chr (128 lor (n land 127))); uv (n lsr 7))
let sv n = uv (if n >= 0 then n lsl 1 else ((- n - 1) lsl 1) lor 1)
let str s = uv (String.length s); Buffer.add_string buf s

(* inside a procedure whose work is dropped (RULES.md, "What is ignored") only the cells it
   writes are noted, so that a later read of them is not taken for a read of an old value *)
let hidden = ref 0
(* inside a C function: what it writes may come from a file, so its values are logged *)
let in_c = ref false
let shown () = !on && !hidden = 0
let enter hide p = if !on then
  if !hidden > 0 then incr hidden else (tag 'P'; uv p; if hide then hidden := 1)
(* what: writes what a dropped procedure was given or gave back *)
let leave what = if !on then begin
  if !hidden > 0 then decr hidden;
  if !hidden = 0 then (what (); tag 'Q') end
(* the head of the list of free cells, read outside the memory procedures *)
let avail v = if shown () then (tag 'V'; sv v)
let test b = if shown () then tag (if b then 'Y' else 'N'); b
let arm i = if shown () then (tag 'C'; uv i)
let ext x = if shown () then (tag 'X'; uv x)
let result v = if shown () then (tag 'E'; v ())

(* when an array grows it moves to a new block: the new number stands for the old one *)
let moved : (int, int) Hashtbl.t = Hashtbl.create 16
let canon b = if b >= !hp0 && b < frame_base then
  (match Hashtbl.find_opt moved b with Some a -> a | None -> b) else b
let grow ob b n = if !on then (let a = canon ob in Hashtbl.replace moved b a; tag 'G'; uv a; uv n)
(* the local variables of the procedures called since the recording began: what they hold follows
   from the rest. No local variable that a command uses is an array, so neither do their places
   say more than the tests do. *)
let local b = b >= !fsp0
(* any other block made since the recording began holds nothing from before it *)
let fresh b = b >= !hp0 && b < frame_base
let key b o = if o >= 1 lsl 26 then failwith "rec: offset" else (b lsl 26) lor o
let get k = match Hashtbl.find_opt seen k with Some s -> s | None -> 0
(* v writes the value read, of the bytes of mask m, to the log. A cell read again is logged
   without its value. For a variable that is not an array this is left out: which one is read is
   the same whenever the tests are. *)
let read b o m v =
  if shown () && not (local b) then begin
    let b = canon b in
    let again () = if b >= G.count || o > 0 then (tag 'r'; uv b; uv o; uv m) in
    if fresh b then again () else begin
      let k = key b o in let s = get k in
      if m land lnot s land 255 <> 0 then begin
        Hashtbl.replace seen k (s lor m); tag 'R'; uv b; uv o; uv m; v () end
      else again () end end
let write b o m v =
  if !on && not (local b) then begin
    let b = canon b in
    if not (fresh b) then (let k = key b o in Hashtbl.replace seen k (get k lor m));
    if !hidden = 0 then begin
      tag (if !in_c then 'w' else 'W'); uv b; uv o; uv m; if !in_c then v () end end
let start hp fsp =
  Hashtbl.reset seen; Hashtbl.reset moved; hp0 := hp; fsp0 := fsp; hidden := 0; in_c := false; on := true

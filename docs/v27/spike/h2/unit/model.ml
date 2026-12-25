(* The extracted Coq functions behind the same commands as ref.c, with the same answers. *)
let z = Big_int_Z.big_int_of_int
let i = Big_int_Z.string_of_big_int
let blk n = Values.new_block (z n) Values.KUndef
let npool = 10000000 and nstr_max = 200001
let sb = z 400000 and pb = z 400001 and ob = z 400002        (* blocks of strstart, strpool, objtab *)
let objentry_cells = 5                                       (* pdftex.web's obj_entry, int0 first *)
let start =
  let io = { Values.io_out = []; io_stdin = []; io_argv0 = []; io_argv = []; io_char_signed = false;
             io_files = []; io_next_handle = z 3; io_fs = []; io_env = []; io_kpse = []; io_cwd = [];
             io_kfmt = []; io_kp = { KTypes.kp_db = None; kp_map = None }; io_in = []; io_eof = [];
             io_gz = []; io_clock = []; io_cstate = [] } in
  { Values.heap = PArray0.make (Uint63.of_int 1048576) Values.empty_block; hp = z 2000;
    fp = Values.frame_base; fsp = Values.frame_base; st_io = io }
let put st b o c = match Values.put_cell st b (z o) c with Some s -> s | None -> failwith "put_cell"
let int st b o = match Values.cell_at st b (z o) with Some (Values.KInt k) -> Big_int_Z.int_of_big_int k | _ -> failwith "cell"
let ptr b = Values.KPtr (b, z 0)
let () =
  let st = ref start in
  let newb b n = st := Values.hput !st b (blk n) in
  Stdlib.List.iter (fun g -> newb g 1) [ProgGlobals.coq_G_strstart; ProgGlobals.coq_G_strpool; ProgGlobals.coq_G_objtab];
  newb sb nstr_max; newb pb npool; newb ob 5000005;
  st := put !st ProgGlobals.coq_G_strstart 0 (ptr sb);
  st := put !st ProgGlobals.coq_G_strpool 0 (ptr pb);
  st := put !st ProgGlobals.coq_G_objtab 0 (ptr ob);
  st := put !st sb 0 (Values.KInt (z 0));
  let nstr = ref 0 in
  let arg k = Interp.XVal (Values.VI (Syntax.TI32, z k)) in
  let ext name args = Boundary.ext (fun _ _ _ -> failwith "callback") name args !st in
  let rec dump b =
    if Big_int_Z.sign_big_int b = 0 then print_string " ." else begin
      let c k = match Boundary.nget !st b (z k) with Some v -> v | None -> failwith "node" in
      Printf.printf " (%s %s %s" (i (c 0)) (i (c 1)) (i (c 4)); dump (c 2); dump (c 3); print_string ")" end in
  let res = function
    | Boundary.Ok v -> i v
    | Boundary.Err (Values.StExternal _) -> "warn"
    | Boundary.Err _ -> "stuck" in
  (try while true do
    let l = input_line stdin in
    let rest = Stdlib.String.sub l 2 (Stdlib.String.length l - 2) in
    match Stdlib.String.get l 0 with
    | 'S' ->
      let k = int !st sb !nstr and n = Stdlib.String.length rest / 2 in
      for j = 0 to n - 1 do
        st := put !st pb (k + j) (Values.KInt (z (int_of_string ("0x" ^ Stdlib.String.sub rest (2 * j) 2))))
      done;
      incr nstr; st := put !st sb !nstr (Values.KInt (z (k + n))); Printf.printf "%d\n" (!nstr - 1)
    | 'P' -> Scanf.sscanf rest "%d %d %d" (fun t key obj ->
        st := put !st ob (objentry_cells * obj) (Values.KInt (z key));
        match ext ProgGlobals.coq_X_avlputobj [arg obj; arg t] with
        | Interp.EOk (_, s) -> st := s; print_endline "put" | _ -> print_endline "stuck")
    | 'F' -> Scanf.sscanf rest "%d %d %d" (fun t k byname ->
        match ext ProgGlobals.coq_X_avlfindobj [arg t; arg k; arg byname] with
        | Interp.EOk (Values.VI (_, v), _) -> print_endline (i v) | _ -> print_endline "stuck")
    | 'D' -> dump (Boundary.cstate !st (z (100 + int_of_string rest))); print_newline ()
    | 'X' -> Scanf.sscanf rest "%d %d %d" (fun a n d -> print_endline (res (Boundary.ext_xn_over_d (z a) (z n) (z d))))
    | 'Z' -> print_endline (res (Boundary.zround (Values.float_of_bits (Big_int_Z.big_int_of_string (Printf.sprintf "%Lu" (Int64.of_string ("0x" ^ rest)))))))
    | _ -> print_endline "bad line"
  done with End_of_file -> ())

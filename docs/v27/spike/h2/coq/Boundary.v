(* The C boundary model, as far as spike H.2 needs it (ADR-015, ADR-014 draft 2.5).

   Each external the translated program calls is either modelled here, from the C
   source of the pinned revision (the file and function are named per case), or
   Stuck (StExternal name): an unmodelled external puts the run outside the tier.
   This is hand-written C semantics, the part of the trusted base that ADR-015 says
   gets the most scrutiny; every case below is a claim to be attested (H.6).

   ENVIRONMENT AUDIT (review A, finding 1; the class, not the instance). Every input of
   a modelled external that is not a function of the program's own state, and how the
   model takes it. Each is either an explicit input that is part of the run's identity
   (Values.io: the driver's SPEC file) or Stuck; none is fixed to a value the real
   function might not produce.
     stdin, stdout, stderr      none (handles)
     setupboundvariable         kpse_var_value: the environment, texmf.cnf, expansion ->
                                io_kpse (explicit, measured in the image); atoi modelled
     topenin                    the command line -> io_argv (explicit; only the measured
                                `-ini`, else Stuck)
     inputln (terminal)         standard input -> io_stdin (explicit)
     loadpoolstrings            none (compiled-in pool)
     makepdftexbanner           none (compiled-in strings; versionstring from C main)
     dateandtime                getenv FORCE_SOURCE_DATE / SOURCE_DATE_EPOCH -> io_env
                                (explicit, C's STREQ and strtoull modelled); time(NULL),
                                localtime and the time zone -> Stuck
     secondsandmicros           gettimeofday -> io_clock (explicit; no reading left: Stuck).
                                Until review A this was a stub returning SOURCE_DATE_EPOCH
                                and 0 microseconds, which gettimeofday never returns:
                                \pdfrandomseed and everything seeded or timed from it gave
                                model outputs the binary never gives (C-107)
     initstarttime              getenv SOURCE_DATE_EPOCH -> io_env (explicit); without it
                                time(NULL): recorded as unknown, any read of it Stuck
     fflush                     none (the model keeps one byte stream per handle and claims
                                no interleaving between them)
     pdfinitmapfile             none (mapfile.c's queue; every reader of it is Stuck)
     synctexinitcommand         the -synctex option (C main, measured command line)
     synctexterminate           the working directory's files (remove()) -> io_fs: the
                                environment class is an empty directory, else Stuck
     getjobname                 the -jobname option: measured command line only, else Stuck
     recorderchangefilename     the -recorder option: measured command line only, else Stuck
     stringcast, aclose, libcfree, ISDIRSEP, uexit
                                none
     getmd5sum                  the file it is given -> io_fs (as getfilesize)
     matchstrings               the C library's regcomp and regexec: no other input (the locale
                                is C's, see below); the patterns outside CLib.v's class: Stuck
     colorstackused, newcolorstack, escapestring, escapename, escapehex, unescapehex,
     avlputobj, avlfindobj, deftounicode, extxnoverd, round, fabs, getlpcode and the
     seven like it              none
     bopenout                   as wopenout: the working directory, the command line
     aopenout                   the working directory (fopen), -output-directory,
                                $TEXMFOUTPUT on failure, shellenabledp (C main): the
                                environment class is a fresh empty writable directory in
                                which a single new name component opens; any other name,
                                and any other command line, Stuck
   Not inputs of these externals, and not modelled anywhere: the process id, random
   numbers, signals (the environment class delivers none), the locale (pdfTeX never calls
   setlocale, so C's applies). *)

From Coq Require Import ZArith List Bool String Ascii PArray Uint63 Sint63 Floats.
From PS Require Import Syntax KTypes Values Interp ProgGlobals PoolData Kpse CLib.
Import ListNotations.
Local Open Scope Z_scope.

(* handles of the three standard streams (C's stdin, stdout, stderr) *)
Definition H_stdin : Z := 0.
Definition H_stdout : Z := 1.
Definition H_stderr : Z := 2.

Definition xint (st : state) (a : xarg) : option Z :=
  match a with
  | XVal (VI _ z) => Some z
  | XLoc l _ _ => match read_loc st TI64 l with LdOk (VI _ z) => Some z | _ =>
                  match read_loc st TI32 l with LdOk (VI _ z) => Some z | _ => None end end
  | _ => None
  end.

Definition xptr (st : state) (a : xarg) : option val :=
  match a with
  | XVal (VP b o) => Some (VP b o)
  | XVal VN => Some VN
  | XLoc l _ _ => match read_loc st TPTR l with LdOk v => Some v | _ => None end
  | _ => None
  end.

Definition xstring (st : state) (a : xarg) : option (list Z) :=
  match xptr st a with Some (VP b o) => cstring 100000 b o st | _ => None end.

Fixpoint lookup_bytes (name : list Z) (env : list (list Z * list Z)) : option (list Z) :=
  match env with
  | [] => None
  | (n, v) :: rest => if list_eq_dec Z.eq_dec n name then Some v else lookup_bytes name rest
  end.

Definition list_eq_dec_bool (a b : list Z) : bool := if list_eq_dec Z.eq_dec a b then true else false.

Definition bytes_of_string (s : string) : list Z :=
  map (fun c => Z.of_nat (Ascii.nat_of_ascii c)) (list_ascii_of_string s).

Definition ext_name (x : Z) : string := nth (Z.to_nat x) ext_names "?"%string.

Definition stuck_ext (x : Z) (st : state) : eres := EStk (StExternal (ext_name x)) st.

Definition ok (st : state) : eres := EOk (VI TI32 0) st.

(* ---------------------------------------------------------------- helpers *)
Definition gint (st : state) (g : Z) : option Z :=
  match cell_at st g 0 with Some (KInt z) => Some z | _ => None end.
Definition gput (st : state) (g : Z) (k : cell) : option state := put_cell st g 0 k.
Definition gptr (st : state) (g : Z) : option (Z * Z) :=
  match cell_at st g 0 with Some (KPtr b o) => Some (b, o) | _ => None end.

Definition with_stdin (st : state) (bytes : list Z) : state := set_io st (io_set_stdin (st_io st) bytes).

Fixpoint cget (k : Z) (l : list (Z * Z)) : Z :=
  match l with [] => 0 | (k', v) :: r => if k =? k' then v else cget k r end.
Definition cstate (st : state) (k : Z) : Z := cget k (io_cstate (st_io st)).
Definition set_cstate (st : state) (k v : Z) : state :=
  set_io st (io_set_cstate (st_io st) ((k, v) :: io_cstate (st_io st))).
(* C-internal variables (static storage, 0 at start) *)
Definition CS_synctex_option_read : Z := 1.       (* synctex.c synctex_ctxt.flags.option_read *)
Definition CS_pdftexbanner_init : Z := 2.         (* utils.c makepdftexbanner's static flag *)
Definition CS_start_time_set : Z := 3.            (* texmfmp.c start_time_set *)
Definition CS_start_time_kind : Z := 4.           (* 1: start_time = SOURCE_DATE_EPOCH (CS_start_time);
                                                     2: start_time = time(NULL), the real clock, whose
                                                     value the model does not have: reading it is Stuck *)
Definition CS_start_time : Z := 5.                (* texmfmp.c start_time, when kind = 1 *)
Definition CS_source_date_epoch_set : Z := 6.     (* texmfmp.c SOURCE_DATE_EPOCH_set *)
Definition CS_force_source_date_set : Z := 7.     (* texmfmp.c FORCE_SOURCE_DATE_set *)

(* constants compiled into the binary, measured by gdb on the reference build *)
Definition ptexbanner : list Z :=                 (* "This is pdfTeX, Version 3.141592653-2.6-1.40.29" *)
  map (fun c => Z.of_nat (Ascii.nat_of_ascii c)) (list_ascii_of_string "This is pdfTeX, Version 3.141592653-2.6-1.40.29").
Definition kpathsea_version_string : list Z :=
  map (fun c => Z.of_nat (Ascii.nat_of_ascii c)) (list_ascii_of_string "kpathsea version 6.4.2").

(* ------------------------------------------------- C's own parsing of environment strings

   The environment and kpathsea's variables are byte strings (Values.io_env, io_kpse); the
   C functions that read them are modelled here, so a value such as FORCE_SOURCE_DATE=01
   or SOURCE_DATE_EPOCH=" 12" means what it means to the binary.
   pdfTeX never calls setlocale (no call in texk/web2c/lib, texk/web2c/pdftexdir or
   texk/kpathsea of r78081), so the C locale's classification applies. *)

(* getenv(3) *)
Definition c_getenv (st : state) (name : string) : option (list Z) :=
  lookup_bytes (bytes_of_string name) (io_env (st_io st)).

(* the C locale's isspace: space, \t \n \v \f \r *)
Definition c_isspace (c : Z) : bool := (c =? 32) || ((9 <=? c) && (c <=? 13)).

Fixpoint skip_space (l : list Z) : list Z :=
  match l with c :: r => if c_isspace c then skip_space r else l | [] => [] end.

(* an optional sign: (negative?, rest) *)
Definition take_sign (l : list Z) : bool * list Z :=
  match l with 45 :: r => (true, r) | 43 :: r => (false, r) | _ => (false, l) end.

(* decimal digits: (value, number of digits, rest) *)
Fixpoint take_digits (l : list Z) (acc : Z) (n : nat) : Z * nat * list Z :=
  match l with
  | c :: r => if (48 <=? c) && (c <=? 57) then take_digits r (acc * 10 + (c - 48)) (S n) else (acc, n, l)
  | [] => (acc, n, [])
  end.

(* glibc strtoull(s, &endptr, 10): (result, the bytes from endptr on, errno = ERANGE).
   No digits: 0, and endptr = s itself. A '-' sign negates in unsigned arithmetic.
   A magnitude above ULLONG_MAX: ULLONG_MAX with ERANGE. *)
Definition two64 : Z := Z.shiftl 1 64.
Definition c_strtoull10 (s : list Z) : Z * list Z * bool :=
  let (neg, t) := take_sign (skip_space s) in
  match take_digits t 0 O with
  | (_, O, _) => (0, s, false)
  | (v, _, rest) => if two64 <=? v then (two64 - 1, rest, true)
                    else ((if neg then Z.modulo (- v) two64 else v), rest, false)
  end.

(* glibc atoi(s) = (int) strtol(s, NULL, 10). A value outside int's range is clamped to
   long's range by strtol and then converted to int (implementation-defined): Stuck, so
   None here means "not modelled" *)
Definition c_atoi (s : list Z) : option Z :=
  let (neg, t) := take_sign (skip_space s) in
  match take_digits t 0 O with
  | (_, O, _) => Some 0
  | (v, _, _) => let z := if neg then - v else v in if in_i32 z then Some z else None
  end.

(* gmtime's calendar (proleptic Gregorian, UTC): days since 1970-01-01 -> (y, m, d),
   H. Hinnant's civil_from_days *)
Definition civil_from_days (z : Z) : Z * Z * Z :=
  let z := z + 719468 in
  let era := Z.div z 146097 in
  let doe := z - era * 146097 in
  let yoe := Z.div (doe - Z.div doe 1460 + Z.div doe 36524 - Z.div doe 146096) 365 in
  let y := yoe + era * 400 in
  let doy := doe - (365 * yoe + Z.div yoe 4 - Z.div yoe 100) in
  let mp := Z.div (5 * doy + 2) 153 in
  let d := doy - Z.div (153 * mp + 2) 5 + 1 in
  let m := if mp <? 10 then mp + 3 else mp - 9 in
  ((if m <=? 2 then y + 1 else y), m, d).

(* texmfmp.c input_line (FILE *f), for a byte stream: bytes go to buffer[first..] until
   LF, CR or EOF (or bufsize), trailing spaces are trimmed, a CR LF counts as one
   terminator, and buffer[first..last] is mapped through xord *)
Fixpoint read_into (n : nat) (bytes : list Z) (bb bo last bufsize : Z) (st : state)
  : option (state * Z * Z * list Z) :=      (* state, last, i (-1 = EOF), rest *)
  match n with
  | O => None
  | S n' =>
    if bufsize <=? last then Some (st, last, -2, bytes)   (* stopped by the size test: i unchanged *)
    else match bytes with
         | [] => Some (st, last, -1, [])
         | c :: rest =>
           if (c =? 10) || (c =? 13) then Some (st, last, c, rest)
           else match put_cell st bb (bo + last) (KInt c) with
                | Some st' => read_into n' rest bb bo (last + 1) bufsize st'
                | None => None end
         end
  end.

Fixpoint trim_spaces (n : nat) (bb bo first last : Z) (st : state) : Z :=
  match n with
  | O => last
  | S n' => if (first <? last) && match cell_at st bb (bo + last - 1) with Some (KInt 32) => true | _ => false end
            then trim_spaces n' bb bo first (last - 1) st else last
  end.

Fixpoint map_xord (n : nat) (bb bo i xg : Z) (st : state) : option state :=
  match n with
  | O => Some st
  | S n' => match cell_at st bb (bo + i) with
            | Some (KInt c) => match cell_at st xg c with
                               | Some k => match put_cell st bb (bo + i) k with
                                           | Some st' => map_xord n' bb bo (i + 1) xg st' | None => None end
                               | None => None end
            | _ => None end
  end.


(* pdftex-pool.c loadpoolstrings (integer spare_size), generated by makecpool from
   pdftex.pool: each string's bytes go to strpool[poolptr++] and makestring() is called;
   0 if the running total of lengths reaches spare_size *)
Fixpoint load_pool (callp : Z -> list cell -> state -> eres) (ss : list (list int)) (i spare g : Z) (st : state) : eres :=
  match ss with
  | [] => EOk (VI TI32 g) st
  | s :: rest =>
    let l := Z.of_nat (List.length s) in
    if spare <=? i + l then EOk (VI TI32 0) st else
    match gptr st G_strpool, gint st G_poolptr with
    | Some (pb, po), Some pp =>
      match put_cells (map (fun c => KInt (zi c)) s) pb (po + pp) st with
      | None => EStk (StBounds "loadpoolstrings") st
      | Some st1 =>
        match gput st1 G_poolptr (KInt (pp + l)) with
        | None => EStk (StBounds "loadpoolstrings") st1
        | Some st2 =>
          match callp P_makestring [] st2 with
          | EOk (VI _ g') st3 => load_pool callp rest (i + l) spare g' st3
          | EOk _ st3 => EStk (StType "makestring result") st3
          | r => r
          end
        end
      end
    | _, _ => EStk (StType "loadpoolstrings globals") st
    end
  end.

(* utils.c maketexstring (const char *s): "" -> getnullstr(); check_buf(poolptr + l,
   poolsize) (pdftex_fail beyond: not modelled); the bytes to strpool[poolptr++];
   last_tex_string = makestring() (last_tex_string is read only by tex_printf, not kept) *)
Definition maketexstring (callp : Z -> list cell -> state -> eres) (bytes : list Z) (st : state) : eres :=
  match bytes with
  | [] => callp P_getnullstr [] st
  | _ =>
    let l := Z.of_nat (List.length bytes) in
    match gptr st G_strpool, gint st G_poolptr, gint st G_poolsize with
    | Some (pb, po), Some pp, Some ps =>
      if ps <? pp + l then EStk (StExternal "maketexstring: pdftex_fail on pool overflow") st else
      match put_cells (map KInt bytes) pb (po + pp) st with
      | Some st1 => match gput st1 G_poolptr (KInt (pp + l)) with
                    | Some st2 => callp P_makestring [] st2
                    | None => EStk (StBounds "maketexstring") st1 end
      | None => EStk (StBounds "maketexstring") st
      end
    | _, _, _ => EStk (StType "maketexstring globals") st
    end
  end.

Definition put_int_at (st : state) (a : xarg) (z : Z) : option state :=
  match a with
  | XLoc l _ _ => match write_loc st CI32 l (VI TI32 z) with WOk st' => Some st' | WStk _ => None end
  | _ => None
  end.

(* the first heap block id after the globals and the string literals *)
Definition nglobals_strings_end : Z := Z.of_nat (List.length globals + List.length strings).

(* C main is modelled for the run's command line (checkpoint 3, cmain_model below; H.2
   measured `pdftex -ini` only, CMain.v): the externals that consult C main's parsed options
   (topenin's arguments, getjobname's c_job_name, the recorder, open_input's and
   open_output's output directory, kpse_out_name_ok's invocation name) are modelled for every
   command line cmain_model accepts; on any other, C main itself is not modelled and every
   external is Stuck (ext, first test) *)
Definition CS_cmain : Z := 15.          (* 0: C main is modelled for this run; else a block holding why not *)
Definition argv_measured (st : state) : bool := cstate st CS_cmain =? 0.

(* texmfmp.c init_start_time: once (start_time_set). SOURCE_DATE_EPOCH set: strtoull,
   FATAL (an error message, exit 1) when *endptr != '\0' or errno != 0 (not modelled:
   Stuck); start_time = epoch (unsigned long long to time_t: implementation-defined above
   LLONG_MAX, Stuck). Unset: start_time = time(NULL), the real clock: the model records
   that start_time is unknown, and whatever reads it is Stuck. The epoch is bounded by
   2^55 so that gmtime's year is far inside int (beyond: not modelled) *)
Definition init_start_time (st : state) : eres :=
  if cstate st CS_start_time_set =? 1 then ok st else
  let st0 := set_cstate st CS_start_time_set 1 in
  match c_getenv st "SOURCE_DATE_EPOCH" with
  | None => ok (set_cstate st0 CS_start_time_kind 2)
  | Some v =>
    match c_strtoull10 v with
    | (u, rest, erange) =>
      if erange || negb (match rest with [] => true | _ => false end)
      then EStk (StExternal "init_start_time: FATAL on an invalid SOURCE_DATE_EPOCH (not modelled)") st0
      else if Z.shiftl 1 63 <=? u then EStk (StConv "SOURCE_DATE_EPOCH to time_t (implementation-defined)") st0
      else if Z.shiftl 1 55 <? u then EStk (StExternal "SOURCE_DATE_EPOCH above 2^55 (not modelled)") st0
      else ok (set_cstate (set_cstate (set_cstate st0 CS_start_time_kind 1) CS_start_time u)
                          CS_source_date_epoch_set 1)
    end
  end.

(* texmfmp.c makepdftime(start_time, start_time_str, utc = true), the string initstarttime
   computes when SOURCE_DATE_EPOCH is set: strftime "D:%Y%m%d%H%M%S" of gmtime (glibc's %Y:
   the year in decimal, unpadded; a gmtime second is never 60), then the offset of local
   time from gmtime, 0 for utc: "Z". Defined for kind 1 (start_time known); for kind 2 the
   string is localtime of the real clock: None (Stuck where it is read) *)
Fixpoint dec_digits (n : nat) (v : Z) (acc : list Z) : list Z :=
  match n with O => acc | S n' => if v <? 10 then (48 + v) :: acc else dec_digits n' (Z.div v 10) ((48 + Z.modulo v 10) :: acc) end.
Definition two_digits (v : Z) : list Z := [48 + Z.div v 10; 48 + Z.modulo v 10].
Definition start_time_str (st : state) : option (list Z) :=
  if negb (cstate st CS_start_time_kind =? 1) then None else
  let e := cstate st CS_start_time in
  let days := Z.div e 86400 in
  let secs := Z.modulo e 86400 in
  let '(y, m, d) := civil_from_days days in
  Some ([68; 58] ++ dec_digits 30 y [] ++ two_digits m ++ two_digits d ++ two_digits (Z.div secs 3600)
        ++ two_digits (Z.modulo (Z.div secs 60) 60) ++ two_digits (Z.modulo secs 60) ++ [90]).

(* gmtime(&t) for 0 <= t <= 2^55, as get_date_and_time stores it *)
Definition put_gmtime (st : state) (e : Z) (a1 a2 a3 a4 : xarg) : eres :=
  let days := Z.div e 86400 in
  let secs := Z.modulo e 86400 in
  let '(y, m, d) := civil_from_days days in
  match put_int_at st a1 (Z.div secs 60) with
  | Some s1 => match put_int_at s1 a2 d with
               | Some s2 => match put_int_at s2 a3 m with
                            | Some s3 => match put_int_at s3 a4 y with
                                         | Some s4 => ok s4 | None => EStk (StType "dateandtime") s3 end
                            | None => EStk (StType "dateandtime") s2 end
               | None => EStk (StType "dateandtime") s1 end
  | None => EStk (StType "dateandtime") st
  end.

(* the run's view of the file system (Kpse.v): the snapshot, the working directory, the
   files this run created (the names it gave fopen), kpathsea's values and format table *)
Definition kenv_of0 (st : state) : kenv :=
  let x := st_io st in mkkenv (io_cwd x) (io_fs x) (map snd (io_files x)) (io_kpse x) (io_kfmt x).

(* openclose.c open_output, reached through texmfmp.c open_out_or_pipe: fopen(name, "w") in
   the working directory (no -output-directory on the measured command line). The
   environment class is a writable working directory, whose files are regular files this run
   may write, each with one name (no links). There fopen succeeds for a name that is one path
   component: non-empty, no '/', not "." or "..", at most NAME_MAX = 255 bytes, and not a
   directory. An existing file is truncated: from then on it is a file this run wrote
   (io_files), whose bytes the model does not give back (Kpse.v file_bytes).
   Stuck: any other name (a subdirectory, an absolute path); a file this run has already
   written; an existing file that an open stream may still be reading (what C reads then
   depends on stdio's buffer). The streams do not record their file, but the bytes not yet
   read from a stream are always the end of its file's bytes, so a stream whose rest is not
   the end of this file's bytes reads another file. (On failure the binary would try
   $TEXMFOUTPUT, a kpathsea variable.) *)
Definition may_read (file rest : list Z) : bool :=
  (List.length rest <=? List.length file)%nat
  && list_eq_dec_bool (skipn (List.length file - List.length rest) file) rest.
Definition writable_name (st : state) (name : list Z) : bool :=
  match name with
  | [] => false
  | _ => negb (existsb (fun c => c =? 47) name)
         && negb (list_eq_dec_bool name [46]) && negb (list_eq_dec_bool name [46; 46])
         && (Z.of_nat (List.length name) <=? 255)
         && negb (existsb (fun hn => list_eq_dec_bool (snd hn) name) (io_files (st_io st)))
         && match fs_stat (kenv_of0 st) true name with
            | KOk SNone => true
            | KOk (SFile (Some c) false) => negb (existsb (fun hb => may_read c (snd hb)) (io_in (st_io st)))
            | _ => false
            end
  end.


Inductive Stuck_or (A : Type) : Type := Ok (a : A) | Err (s : stuck).
Arguments Ok {A} a. Arguments Err {A} s.

(* ================================================================ spike H.3: the format file

   The externals pdfTeX's format loading and dumping call (tex.ch, texmfmp.h, texmfmp.c,
   openclose.c, writeimg.c, tounicode.c of r78081), modelled from their C source. The
   compressed format is read through zlib (gzdopen/gzread); decompression is outside the
   model (TB-7): the run's identity gives, per path, the decompressed stream (io_gz), and
   what the model dumps is the uncompressed stream gzwrite receives. *)

Definition CS_fullnameoffile : Z := 8.            (* texmfmp.c fullnameoffile: a block id, 0 = NULL *)
Definition CS_image_limit : Z := 9.               (* writeimg.c image_limit (0 in static storage) *)
Definition CS_tounicode_tree : Z := 10.           (* tounicode.c glyph_unicode_tree: 0 = NULL *)

Definition alloc_cells (cs : list cell) (st : state) : option (state * Z) :=
  if frame_base <=? hp st + 1 then None else       (* frames start at frame_base *)
  let b := hp st in
  let st1 := hput (mkst (heap st) (b + 1) (fp st) (fsp st) (st_io st)) b
                  (new_block (Z.max 1 (Z.of_nat (List.length cs))) KUndef) in
  match put_cells cs b 0 st1 with Some st2 => Some (st2, b) | None => None end.

Definition free_block (st : state) (b : Z) : state := hput st b empty_block.

Definition gfile (st : state) (g : Z) : option Z :=
  match cell_at st g 0 with Some (KFile h) => Some h | _ => None end.

Fixpoint lookup_in (h : Z) (l : list (Z * list Z)) : option (list Z) :=
  match l with [] => None | (h', b) :: r => if h =? h' then Some b else lookup_in h r end.
Fixpoint set_in (h : Z) (v : list Z) (l : list (Z * list Z)) : list (Z * list Z) :=
  match l with [] => [(h, v)] | (h', b) :: r => if h =? h' then (h, v) :: r else (h', b) :: set_in h v r end.
Fixpoint drop_in (h : Z) (l : list (Z * list Z)) : list (Z * list Z) :=
  match l with [] => [] | (h', b) :: r => if h =? h' then r else (h', b) :: drop_in h r end.

Fixpoint lookup_find (f m : Z) (name : list Z) (t : list (Z * Z * list Z * list Z)) : option (list Z) :=
  match t with
  | [] => None
  | (f', m', n, r) :: rest => if (f =? f') && (m =? m') && list_eq_dec_bool n name then Some r
                              else lookup_find f m name rest
  end.

(* C's sizeof of an (un)dumped item, by its storage type; texmfmem.h: memoryword and
   twohalves are 8 bytes, fourquarters and fmemoryword 4 *)
Definition item_size (c : ct) : option Z :=
  match c with
  | CU8 | CS8 | CC8 => Some 1 | CU16 | CS16 => Some 2 | CI32 => Some 4
  | CI64 | CW8 | CF64 => Some 8 | CW4 => Some 4 | _ => None
  end.

(* big-endian: the format file's byte order (texmfmp.c do_dump/do_undump swap every item
   on a little-endian host, swap_items) *)
Fixpoint be_value (bs : list Z) (acc : Z) : Z :=
  match bs with [] => acc | b :: r => be_value r (acc * 256 + b) end.
Fixpoint be_bytes (n : nat) (v : Z) (acc : list Z) : list Z :=
  match n with O => acc | S n' => be_bytes n' (Z.shiftr v 8) (Z.land v 255 :: acc) end.

Definition signed_of (bits u : Z) : Z := if Z.testbit u (bits - 1) then u - Z.shiftl 1 bits else u.

(* one undumped item: the cell its bytes make in a cell of storage type c *)
Definition cell_of_bytes (c : ct) (bs : list Z) : option cell :=
  let u := be_value bs 0 in
  match c with
  | CU8 | CC8 | CU16 => Some (KInt u)
  | CS8 => Some (KInt (signed_of 8 u)) | CS16 => Some (KInt (signed_of 16 u))
  | CI32 => Some (KInt (signed_of 32 u)) | CI64 => Some (KInt (signed_of 64 u))
  | CW8 => Some (KWord u 255) | CW4 => Some (KWord u 15)
  | CF64 => (* a NaN's payload is not kept by the model: not modelled *)
            if (Z.land (Z.shiftr u 52) 2047 =? 2047) && negb (Z.land u (Z.ones 52) =? 0) then None
            else Some (KDbl (float_of_bits u))
  | _ => None
  end.

(* one dumped item: its bytes, from a cell of storage type c; an indeterminate byte (a
   never-written cell or word byte) is the binary's garbage: not modelled, None *)
Definition bytes_of_cell (c : ct) (k : cell) : option (list Z) :=
  match item_size c, k with
  | Some n, KInt z => Some (be_bytes (Z.to_nat n) (Z.modulo z (Z.shiftl 1 (8 * n))) [])
  | Some n, KWord bits mask => if mask =? Z.ones n then Some (be_bytes (Z.to_nat n) bits []) else None
  | Some n, KDbl f => match bits_of_float f with Some b => Some (be_bytes (Z.to_nat n) b []) | None => None end
  | _, _ => None
  end.

Fixpoint take (n : nat) (l : list Z) : option (list Z * list Z) :=
  match n with
  | O => Some ([], l)
  | S n' => match l with [] => None | x :: r => match take n' r with Some (a, b) => Some (x :: a, b) | None => None end end
  end.

Fixpoint undump_cells (k : nat) (c : ct) (sz : nat) (bs : list Z) (acc : list cell) : option (list cell * list Z) :=
  match k with
  | O => Some (rev_append acc [], bs)
  | S k' => match take sz bs with
            | Some (item, rest) => match cell_of_bytes c item with
                                   | Some cl => undump_cells k' c sz rest (cl :: acc)
                                   | None => None end
            | None => None
            end
  end.

(* texmfmp.c do_undump(p, sizeof(base), len, fmtfile): gzread of len items, FATAL when
   fewer bytes remain (not modelled: Stuck); swap_items; the items land in consecutive
   cells from base. Returns the new state and the integer values (for the checked forms). *)
Definition do_undump (st : state) (a : xarg) (len : Z) : Stuck_or (state * list cell) :=
  match a, gfile st G_fmtfile with
  | XLoc l c _, Some h =>
    match lsl l, item_size c, lookup_in h (io_in (st_io st)) with
    | None, Some n, Some bs =>
      if (len <? 0) || negb (in_i32 (n * len)) then Err (StConv "undump: item_size * nitems outside int") else
      match undump_cells (Z.to_nat len) c (Z.to_nat n) bs [] with
      | None => Err (StExternal "do_undump: FATAL (short format file) or an item not modelled")
      | Some (cells, rest) =>
        match put_cells cells (lb l) (Values.lo l) st with
        | Some st1 => Ok (set_io st1 (io_set_in (st_io st1) (set_in h rest (io_in (st_io st1)))), cells)
        | None => Err (StBounds "undump")
        end
      end
    | _, _, _ => Err (StType "undump: base or fmtfile")
    end
  | _, _ => Err (StType "undump arguments")
  end.

Definition emit_handle (h : Z) (bytes : list Z) (st : state) : state :=
  set_io st (io_set_out (st_io st) (out_append h bytes (io_out (st_io st)))).

(* texmfmp.c do_dump(p, sizeof(base), len, fmtfile): swap_items, gzwrite (a write failure
   is outside the environment class), swap back *)
Definition do_dump (st : state) (a : xarg) (len : Z) : Stuck_or state :=
  match a, gfile st G_fmtfile with
  | XLoc l c _, Some h =>
    match lsl l, item_size c, read_cells (Z.to_nat len) (lb l) (Values.lo l) st with
    | None, Some n, Some ks =>
      if (len <? 0) || negb (in_i32 (n * len)) then Err (StConv "dump: item_size * nitems outside int") else
      match fold_right (fun k acc => match bytes_of_cell c k, acc with
                                     | Some b, Some r => Some (b ++ r) | _, _ => None end) (Some []) ks with
      | Some bytes => Ok (emit_handle h bytes st)
      | None => Err (StUninit)
      end
    | _, _, None => Err (StBounds "dump")
    | _, _, _ => Err (StType "dump: base")
    end
  | _, _ => Err (StType "dump arguments")
  end.

(* the stream of handle h: the terminal (0, standard input) or an open input stream; after a
   read, its bytes not yet read, and whether getc met the end of the file (which sets the
   stream's end-of-file indicator; the terminal's is never read, so it is not kept) *)
Definition stream_bytes (st : state) (h : Z) : option (list Z) :=
  if h =? 0 then Some (io_stdin (st_io st)) else lookup_in h (io_in (st_io st)).
Definition store_stream (st : state) (h : Z) (rest : list Z) (eof_hit : bool) : state :=
  if h =? 0 then with_stdin st rest else
  let st1 := set_io st (io_set_in (st_io st) (set_in h rest (io_in (st_io st)))) in
  if eof_hit then (if existsb (fun e => e =? h) (io_eof (st_io st1)) then st1
                   else set_io st1 (io_set_eof (st_io st1) (h :: io_eof (st_io st1)))) else st1.

(* texmfmp.c input_line (FILE *f) on the stream of handle h *)
Definition input_line_h (st : state) (h : Z) : eres :=
  match gint st G_first, gint st G_bufsize, gptr st G_buffer, gint st G_maxbufstack, stream_bytes st h with
  | Some first, Some bufsize, Some (bb, bo), Some mbs, Some bytes =>
    match read_into (Z.to_nat (bufsize - first + 2)) bytes bb bo first bufsize st with
    | None => EStk (StBounds "input_line") st
    | Some (st1, last, i, rest) =>
      (* input_line sets last = first before it reads: at the end of the file it returns
         false with last = first (H.2's terminal-only model did not write last on this path;
         a \read at the end of a file showed the previous line, kp-openin) *)
      if (i =? -1) && (last =? first) then
        match gput st1 G_last (KInt first) with
        | Some st1' => EOk (VI TI32 0) (store_stream st1' h rest true)
        | None => EStk (StBounds "input_line last") st1
        end
      else if i =? -2 then EStk (StExternal "input_line: buffer full (stderr message, uexit(1)) not modelled") st1
      else
        match put_cell st1 bb (bo + last) (KInt 32) with
        | None => EStk (StBounds "input_line") st1
        | Some st2 =>
          let st3 := if mbs <=? last then match gput st2 G_maxbufstack (KInt last) with Some s => s | None => st2 end else st2 in
          (* after a CR, getc reads one more byte: an LF is consumed, any other byte is
             pushed back (ungetc), and EOF sets the indicator *)
          let rest' := if i =? 13 then match rest with 10 :: r => r | _ => rest end else rest in
          let eof_hit := (i =? -1) || ((i =? 13) && match rest with [] => true | _ => false end) in
          let last' := trim_spaces (Z.to_nat (last - first)) bb bo first last st3 in
          match map_xord (Z.to_nat (last' - first + 1)) bb bo first G_xord st3 with
          | None => EStk (StBounds "input_line xord") st3
          | Some st4 => match gput st4 G_last (KInt last') with
                        | Some st5 => EOk (VI TI32 1) (store_stream st5 h rest' eof_hit)
                        | None => EStk (StBounds "input_line") st4 end
          end
        end
    end
  | _, _, _, _, None => EStk (StExternal "input_line on a stream that is not an open input stream") st
  | _, _, _, _, _ => EStk (StType "input_line globals") st
  end.

(* ================================================================ boundary step: file input

   kpathsea's search is Kpse.v (a pure function of the run's explicit inputs). The glue
   below is openclose.c open_input and its callers (texmfmp.h aopenin = open_in_or_pipe,
   bopenin, wopenin), the stdio reads TeX makes on what they open (getc, feof, web2c's eof,
   input_line), and the small externals around \input. *)

Definition kenv_of (st : state) : kenv := kenv_of0 st.

(* kpse_find_file (name, format, must_exist), with kpathsea's state kept in io_kp *)
Definition st_find_file (st : state) (name : list Z) (fmt : Z) (must_exist : bool) : Stuck_or (state * option (list Z)) :=
  match find_file (kenv_of st) (io_kp (st_io st)) name fmt must_exist with
  | KOk (kp', r) => Ok (set_io st (io_set_kp (st_io st) kp'), r)
  | KStk m => Err (StExternal m)
  end.

Definition kpse_tex_format : Z := 26.
Definition kpse_tfm_format : Z := 3.
Definition kpse_fmt_format : Z := 10.
Definition kpse_vf_format : Z := 33.

Definition set_eof (st : state) (h : Z) : state :=
  if existsb (fun e => e =? h) (io_eof (st_io st)) then st else set_io st (io_set_eof (st_io st) (h :: io_eof (st_io st))).

(* C getc(f) on an input stream: the next byte, or EOF (-1), which sets the end-of-file
   indicator *)
Definition getc_h (st : state) (h : Z) : Stuck_or (state * Z) :=
  match lookup_in h (io_in (st_io st)) with
  | Some (b :: rest) => Ok (set_io st (io_set_in (st_io st) (set_in h rest (io_in (st_io st)))), b)
  | Some [] => Ok (set_eof st h, -1)
  | None => Err (StExternal "getc on a stream that is not an open input stream")
  end.

(* openclose.c open_input (FILE **f_ptr, int filefmt, const_string fopen_mode), for a
   format >= 0 and the measured command line (output_directory NULL; the recorder off):
   *f_ptr = NULL; free (fullnameoffile), = NULL; must_exist = (filefmt != kpse_tex_format
   || texinputtype) && filefmt != kpse_vf_format; fname = kpse_find_file (nameoffile + 1,
   filefmt, must_exist); found: fullnameoffile = xstrdup (fname); a leading "./" is removed
   unless nameoffile + 1 starts with one; xfopen (fname) (the snapshot must hold its bytes:
   it is a file kpathsea just found readable, so the FATAL branch is outside the class);
   free (nameoffile); namelength = strlen (fname); nameoffile = xmalloc (namelength + 2)
   (its cell 0 never written); strcpy (nameoffile + 1, fname). For kpse_tfm_format,
   tfmtemp = getc ( *f_ptr). The stream's bytes are the file's, or (gz = true: the
   texmfmp.h wopenin macro's gzdopen) the decompressed stream io_gz gives for the path
   (TB-7). Returns the new state and whether *f_ptr is non-NULL *)
Definition open_input (st : state) (l : loc) (fmt : Z) (gz : bool) : eres :=
  if negb (argv_measured st) then EStk (StExternal "open_input: a command line other than the measured one (output directory, recorder)") st else
  match gptr st G_nameoffile, gint st G_texinputtype with
  | Some (nb, no), Some tit =>
    if negb (no =? 0) then EStk (StType "open_input: nameoffile is not a block's start") st else
    match cstring 100000 nb 1 st with
    | None => EStk (StType "open_input: nameoffile") st
    | Some name =>
      let fb0 := cstate st CS_fullnameoffile in
      let st0 := set_cstate (if fb0 =? 0 then st else free_block st fb0) CS_fullnameoffile 0 in
      match write_loc st0 CFILE l VN with
      | WStk s0 => EStk s0 st0
      | WOk st1 =>
        let must_exist := (negb (fmt =? kpse_tex_format) || negb (tit =? 0)) && negb (fmt =? kpse_vf_format) in
        match st_find_file st1 name fmt must_exist with
        | Err s0 => EStk s0 st1
        | Ok (st2, None) => EOk (VI TI32 0) st2
        | Ok (st2, Some fname0) =>
          match alloc_cells (map KInt (fname0 ++ [0])) st2 with
          | None => EStk (StOther "heap blocks exhausted") st2
          | Some (st3, fb) =>
            let st4 := set_cstate st3 CS_fullnameoffile fb in
            let fname := match fname0, name with
                         | 46 :: 47 :: _, 46 :: 47 :: _ => fname0
                         | 46 :: 47 :: rest, _ => rest
                         | _, _ => fname0 end in
            let stream := if gz then match lookup_bytes fname (io_gz (st_io st4)) with
                                     | Some s => KOk s
                                     | None => KStk "gzdopen: the run's identity gives no decompressed stream for this path"
                                     end
                          else file_bytes (kenv_of st4) fname in
            match stream with
            | KStk m => EStk (StExternal m) st4
            | KOk bytes =>
              match alloc_cells (KUndef :: map KInt (fname ++ [0])) (free_block st4 nb) with
              | None => EStk (StOther "heap blocks exhausted") st4
              | Some (st5, nb') =>
                match gput st5 G_nameoffile (KPtr nb' 0) with
                | None => EStk (StBounds "nameoffile") st5
                | Some st6 =>
                  match gput st6 G_namelength (KInt (Z.of_nat (List.length fname))) with
                  | None => EStk (StBounds "namelength") st6
                  | Some st7 =>
                    let x0 := st_io st7 in
                    let h := io_next_handle x0 in
                    let st8 := set_io st7 (io_set_in (io_set_files x0 (io_files x0) (h + 1)) ((h, bytes) :: io_in x0)) in
                    match write_loc st8 CFILE l (VFile h) with
                    | WStk s0 => EStk s0 st8
                    | WOk st9 =>
                      if fmt =? kpse_tfm_format then
                        match getc_h st9 h with
                        | Ok (st10, c) => match gput st10 G_tfmtemp (KInt c) with
                                          | Some st11 => EOk (VI TI32 1) st11
                                          | None => EStk (StBounds "tfmtemp") st10 end
                        | Err s0 => EStk s0 st9
                        end
                      else EOk (VI TI32 1) st9
                    end
                  end
                end
              end
            end
          end
        end
      end
    end
  | _, _ => EStk (StType "open_input: nameoffile or texinputtype") st
  end.

(* texmfmp.h wopenin(f) = open_input (&f, DUMP_FORMAT, "rb") && gzdopen (the stream) *)
Definition wopenin (st : state) (a : xarg) : eres :=
  match a with
  | XLoc l CFILE _ => open_input st l kpse_fmt_format true
  | _ => EStk (StType "wopenin arguments") st
  end.

(* the FILE * an argument holds: a value, or a variable holding one *)
Definition xfile (st : state) (a : xarg) : option val :=
  match a with
  | XVal (VFile h) => Some (VFile h)
  | XVal VN => Some VN
  | XLoc l _ _ => match read_loc st TFILE l with LdOk v => Some v | _ => None end
  | _ => None
  end.

(* synctex.c synctexstartinput: _synctex_read_command_line_option (one shot, see
   synctexinitcommand); SyncTeX is not off (only -synctex=0 or synctexabort turn it off,
   and neither is modelled); synctex_tag_counter (unsigned, static) is incremented while
   ~counter > 0, else Stuck; SYNCTEX_CURRENT_TAG = curinput.synctextagfield (cell 6 of
   curinput) = counter. The first file: root_name = generic_synctex_get_current_name ()
   (C-internal, read only when a .synctex file is written, which is Stuck). Later files:
   SYNCTEX_FILE is NULL (never opened here), so synctex_dot_open (): with SYNCTEX_VALUE
   (zeqtb[synctexoffset].cint) = 0 it returns NULL and nothing happens; non-zero opens the
   .synctex file: Stuck *)
Definition CS_synctex_tag_counter : Z := 13.
Definition CS_synctex_off : Z := 18.      (* synctex.c synctex_ctxt.flags.off (SYNCTEX_IS_OFF) *)
Definition curinput_synctextag : loc := mkloc G_curinput 6 None.
Definition synctex_value (st : state) : option Z :=
  match gint st G_synctexoffset, gptr st G_zeqtb with
  | Some off, Some (b, o) => match read_loc st TI32 (mkloc b (o + off) (Some (4, 4, SkS))) with
                             | LdOk (VI _ v) => Some v | _ => None end
  | _, _ => None
  end.

(* texmfmp.h wopenout(f) = open_output(&f, "wb") && gzdopen && gzsetparams(f, 1,
   Z_DEFAULT_STRATEGY) == Z_OK: open_output as for aopenout (the same environment class
   and name restriction); the model keeps the uncompressed stream gzwrite receives.
   texmfmp.h bopenout(f) = open_output (&(f), "wb"): the same without the gz layer (who =
   the external's name, for the Stuck reasons) *)
Definition open_output (who : string) (st : state) (a : xarg) : eres :=
  if negb (argv_measured st) then EStk (StExternal (who ++ ": a command line other than the measured one")%string) st else
  match a, gptr st G_nameoffile with
  | XLoc l CFILE _, Some (nb, no) =>
    match cstring 100000 nb (no + 1) st with
    | Some name =>
      if negb (writable_name st name) then EStk (StExternal (who ++ ": a name outside the working directory, or a file already written or still open (not modelled)")%string) st else
      let x0 := st_io st in
      let h := io_next_handle x0 in
      let st1 := set_io st (io_set_files x0 ((h, name) :: io_files x0) (h + 1)) in
      match write_loc st1 CFILE l (VFile h) with
      | WOk st2 => EOk (VI TI32 1) st2
      | WStk s0 => EStk s0 st1
      end
    | None => EStk (StType "open_output name") st
    end
  | _, _ => EStk (StType "open_output arguments") st
  end.

Fixpoint all_in_range (lo hi : Z) (ks : list cell) : bool :=
  match ks with
  | [] => true
  | KInt v :: r => (lo <=? v) && (v <=? hi) && all_in_range lo hi r
  | _ :: _ => false
  end.

(* tounicode.c undumptounicode, the records of the glyph-to-unicode AVL tree as the dump has
   them: dumpcharptr(name) (an integer x = strlen + 1, then x bytes, the NUL included);
   generic_dump(code) (an integer); if code = UNI_STRING (-2), dumpcharptr(unicode_seq).
   A NULL name or sequence is pdftex_fail; a name equal to an earlier one fails avl_probe's
   assert: both Stuck. The model keeps the records' bytes and re-dumps them in the order
   dumptounicode's in-order traversal gives, which is the order of strcmp on the names; it
   requires the undumped names to be strictly increasing (then that order is the file's
   order) and every string to have no NUL before its last byte (else strlen would differ),
   and is Stuck otherwise. *)
Definition CS_tounicode_count : Z := 11.
Definition CS_tounicode_len : Z := 12.

Fixpoint lt_bytes (a b : list Z) : bool :=          (* strcmp(a, b) < 0, unsigned bytes *)
  match a, b with
  | [], [] => false | [], _ :: _ => true | _ :: _, [] => false
  | x :: a', y :: b' => if x <? y then true else if y <? x then false else lt_bytes a' b'
  end.

Definition cstring_ok (bs : list Z) : bool :=        (* ends in its only NUL *)
  match rev' bs with 0 :: r => negb (existsb (fun c => c =? 0) r) | _ => false end.

(* one dumpcharptr record: (its bytes, the string, the rest) *)
Definition take_charptr (bs : list Z) : option (list Z * list Z * list Z) :=
  match take 4 bs with
  | Some (b4, r1) =>
    let x := signed_of 32 (be_value b4 0) in
    if (x <=? 0) || (Z.shiftl 1 20 <? x) then None else
    match take (Z.to_nat x) r1 with
    | Some (str, r2) => if cstring_ok str then Some (b4 ++ str, str, r2) else None
    | None => None
    end
  | None => None
  end.

Fixpoint parse_tounicode (n : nat) (bs : list Z) (prev : option (list Z)) (acc : list Z)
  : option (list Z * list Z) :=                       (* (record bytes, reversed), rest *)
  match n with
  | O => Some (acc, bs)
  | S n' =>
    match take_charptr bs with
    | Some (rec1, name, r1) =>
      if match prev with Some p => negb (lt_bytes p name) | None => false end then None else
      match take 4 r1 with
      | Some (cb, r2) =>
        if signed_of 32 (be_value cb 0) =? -2 then
          match take_charptr r2 with
          | Some (rec2, _, r3) => parse_tounicode n' r3 (Some name) (rev_append (rec1 ++ cb ++ rec2) acc)
          | None => None
          end
        else parse_tounicode n' r2 (Some name) (rev_append (rec1 ++ cb) acc)
      | None => None
      end
    | None => None
    end
  end.

Definition undump_result (r : Stuck_or (state * list cell)) (st : state) : eres :=
  match r with Ok (st', _) => ok st' | Err s0 => EStk s0 st end.

(* cpascal.h printcstring(STR): printchar (the translated procedure) on each byte before the
   NUL; a plain char converted to printchar's ASCIIcode parameter (unsigned char) is the
   byte, on either signedness *)
Fixpoint print_bytes (callp : Z -> list cell -> state -> eres) (bs : list Z) (st : state) : eres :=
  match bs with
  | [] => ok st
  | c :: r => match callp P_printchar [KInt c] st with
              | EOk _ st1 => print_bytes callp r st1
              | e => e
              end
  end.

Definition CS_promptmsg : Z := 14.   (* the block holding cpascal.h's promptfilenamehelpmsg *)

(* ================================================================ boundary step, checkpoint 3: C main

   What TeX Live's C main (texmfmp.c main, maininit, parse_options, get_input_file_name,
   parse_first_line, init_shell_escape) writes before mainbody that depends on the command
   line, modelled for the options of the oracle's allow-lists (_oracle.py: a graded run's
   -interaction=MODE, -halt-on-error, -file-line-error, -draftmode and one file; run_engine's
   -ini, -etex, -jobname=NAME, -progname=pdflatex). The rest of C main's writes are the gdb
   measurement (CMain.v, `pdftex -ini`), which does not depend on the command line within this
   class: checked by measuring seven command lines (H-boundary-report.md, checkpoint 3), whose
   differences from `pdftex -ini` are exactly the globals written here.

   Not modelled (C main Stuck: the first external call of mainbody, setupboundvariable,
   reports it, and nothing observable happens before that call): any other option or an
   option form getopt_long_only would accept besides -NAME, --NAME, -NAME=VALUE,
   --NAME=VALUE (abbreviations, "--", the value in the next word); -recorder (a .fls file);
   -translate-file (a TCX file); a program name other than pdftex or pdflatex (iniversion and
   virtex by name); a warning C main writes on stderr (an unknown -interaction value, -etex
   without -ini, an unbalanced quote); a main input file name with a space or a quote
   (normalize_quotes); a main input file whose first line starts with "%&" (parse_first_line
   would read a format name or a TCX file); output_comment set. *)

Definition CS_jobname : Z := 16.        (* texmfmp.c c_job_name: 0 NULL, else a block (the bytes, NUL) *)
Definition CS_topenin_done : Z := 17.   (* topenin's `argc = 0`: the arguments were copied once *)

Record copts : Type := mkcopts {
  co_ini : bool; co_etex : bool; co_inter : Z; co_halt : bool; co_fle : bool; co_draft : bool;
  co_job : option (list Z); co_prog : option (list Z); co_rest : list (list Z) }.

Definition copts0 : copts := mkcopts false false 4 false false false None None [].

Fixpoint split_eq (l acc : list Z) : list Z * option (list Z) :=
  match l with
  | [] => (rev' acc, None)
  | c :: r => if c =? 61 then (rev' acc, Some r) else split_eq r (c :: acc)
  end.

Definition is_none {A} (o : option A) : bool := match o with None => true | Some _ => false end.

(* parse_options: getopt_long_only with "+" (stop at the first non-option) *)
Fixpoint parse_opts (args : list (list Z)) (o : copts) : kr copts :=
  match args with
  | [] => KOk o
  | a :: r =>
    if negb (hdq C_MINUS a) || beq a [C_MINUS] then
      KOk (mkcopts (co_ini o) (co_etex o) (co_inter o) (co_halt o) (co_fle o) (co_draft o) (co_job o) (co_prog o) args)
    else
    let body := if hdq C_MINUS (tl a) then tl (tl a) else tl a in
    let '(nm, v) := split_eq body [] in
    let flag := is_none v in
    if beq nm (zs "ini") && flag then
      parse_opts r (mkcopts true (co_etex o) (co_inter o) (co_halt o) (co_fle o) (co_draft o) (co_job o) (co_prog o) [])
    else if beq nm (zs "etex") && flag then
      parse_opts r (mkcopts (co_ini o) true (co_inter o) (co_halt o) (co_fle o) (co_draft o) (co_job o) (co_prog o) [])
    else if beq nm (zs "halt-on-error") && flag then
      parse_opts r (mkcopts (co_ini o) (co_etex o) (co_inter o) true (co_fle o) (co_draft o) (co_job o) (co_prog o) [])
    else if beq nm (zs "file-line-error") && flag then
      parse_opts r (mkcopts (co_ini o) (co_etex o) (co_inter o) (co_halt o) true (co_draft o) (co_job o) (co_prog o) [])
    else if beq nm (zs "draftmode") && flag then
      parse_opts r (mkcopts (co_ini o) (co_etex o) (co_inter o) (co_halt o) (co_fle o) true (co_job o) (co_prog o) [])
    else if beq nm (zs "interaction") then
      match v with
      | Some m =>
        let mode := if beq m (zs "batchmode") then 0 else if beq m (zs "nonstopmode") then 1
                    else if beq m (zs "scrollmode") then 2 else if beq m (zs "errorstopmode") then 3 else -1 in
        if mode <? 0 then KStk "C main: an unknown -interaction value (a warning on stderr)"
        else parse_opts r (mkcopts (co_ini o) (co_etex o) mode (co_halt o) (co_fle o) (co_draft o) (co_job o) (co_prog o) [])
      | None => KStk "C main: -interaction with its value in the next word"
      end
    else if beq nm (zs "jobname") then
      match v with
      | Some j => if has_byte C_SP j || has_byte 34 j then KStk "C main: a -jobname with a space or a quote (normalize_quotes)"
                  else parse_opts r (mkcopts (co_ini o) (co_etex o) (co_inter o) (co_halt o) (co_fle o) (co_draft o) (Some j) (co_prog o) [])
      | None => KStk "C main: -jobname with its value in the next word"
      end
    else if beq nm (zs "progname") then
      match v with
      | Some p => if beq p (zs "pdflatex")
                  then parse_opts r (mkcopts (co_ini o) (co_etex o) (co_inter o) (co_halt o) (co_fle o) (co_draft o) (co_job o) (Some p) [])
                  else KStk "C main: a -progname other than pdflatex"
      | None => KStk "C main: -progname with its value in the next word"
      end
    else KStk "C main: a command-line option outside the modelled allow-list"
  end.

Definition var_yes (x : io) (name : string) : bool :=
  match lookup_bytes (bytes_of_string name) (io_kpse x) with
  | Some (c :: _) => (c =? 116) || (c =? 121) || (c =? 49)
  | _ => false
  end.

(* what C main computes from the command line: the parsed options, the program name, the
   main input file kpathsea found (get_input_file_name, at C main: kpathsea's state after it),
   the dump name *)
Definition cmain_compute (x : io) : kr (copts * list Z * kpst * list Z) :=
  match parse_opts (io_argv x) copts0 with
  | KStk m => KStk m
  | KOk o =>
    let base := xbasename (io_argv0 x) in
    let prog := match co_prog o with Some p => p | None => base end in
    if negb (beq base (zs "pdftex") || beq base (zs "pdflatex")) then KStk "C main: a program name other than pdftex or pdflatex"
    else if co_etex o && negb (co_ini o) then KStk "C main: -etex without -ini (a warning on stderr)"
    else if negb (is_none (lookup_bytes (bytes_of_string "output_comment") (io_kpse x))) then KStk "C main: output_comment is set"
    else
    let env := mkkenv (io_cwd x) (io_fs x) [] (io_kpse x) (io_kfmt x) in
    let sought := match co_rest o with f :: _ => if hdq 38 f || hdq 92 f then None else Some f | [] => None end in
    let found :=
      match sought with
      | None => KOk (io_kp x, None)
      | Some f => if has_byte C_SP f || has_byte 34 f then KStk "C main: a main input file name with a space or a quote (normalize_quotes)"
                  else find_file env (io_kp x) f 26 false
      end in
    match found with
    | KStk m => KStk (String.append "C main: " m)
    | KOk (kp1, mf) =>
      (* parse_first_line, when parse_first_line is yes (dump_name and translate_filename are
         still NULL here) *)
      let pfl := match mf with
                 | Some path => if negb (var_yes x "parse_first_line") then KOk tt else
                                match file_bytes env path with
                                | KStk m => KStk (String.append "C main: parse_first_line: " m)
                                | KOk bs => match read_lines bs [] [] with
                                            | first :: _ => if hdq 37 first && hdq 38 (tl first)
                                                            then KStk "C main: a %& first line (parse_first_line)" else KOk tt
                                            | [] => KOk tt
                                            end
                                end
                 | None => KOk tt
                 end in
      match pfl with
      | KStk m => KStk m
      | KOk _ =>
        let dump := match mf, io_argv x with
                    | None, a1 :: _ => if hdq 38 a1 then tl a1 else prog
                    | _, _ => prog
                    end in
        KOk (o, prog, kp1, dump)
      end
    end
  end.

Definition put_global (g : Z) (k : cell) (st : state) : state :=
  match put_cell st g 0 k with Some s => s | None => st end.

Definition alloc_bytes (bs : list Z) (st : state) : state * Z :=
  match alloc_cells (map KInt (bs ++ [0])) st with Some (st1, b) => (st1, b) | None => (st, 0) end.

(* the globals C main writes that depend on the command line (they overwrite CMain.v's
   values for `pdftex -ini`, to which they are equal on that command line) *)
Definition cmain_model (st0 : state) : state :=
  let x := st_io st0 in
  match cmain_compute x with
  | KStk m => let (st1, b) := alloc_bytes (bytes_of_string m) st0 in set_cstate st1 CS_cmain (Z.max b 1)
  | KOk (o, prog, kp1, dump) =>
    let st1 := set_io st0 (io_set_kp x kp1) in
    let fdef := [C_SP] ++ dump ++ (if (4 <? Z.of_nat (List.length dump)) && ends_with (zs ".fmt") dump then [] else zs ".fmt") in
    let (st2, bd) := alloc_bytes dump st1 in
    let (st3, bf) := alloc_bytes fdef st2 in
    let '(sh, rs) := match lookup_bytes (bytes_of_string "shell_escape") (io_kpse x) with
                     | Some (c :: _) => if (c =? 116) || (c =? 121) || (c =? 49) then (1, 0) else if c =? 112 then (1, 1) else (0, 0)
                     | _ => (0, 0) end in
    let st4 := match co_job o with
               | Some j => let (s, bj) := alloc_bytes j st3 in set_cstate s CS_jobname bj
               | None => st3 end in
    let b2z (b : bool) : Z := if b then 1 else 0 in
    put_global G_iniversion (KInt (b2z (co_ini o)))
    (put_global G_etexp (KInt (b2z (co_etex o)))
    (put_global G_interactionoption (KInt (co_inter o))
    (put_global G_haltonerrorp (KInt (b2z (co_halt o)))
    (put_global G_filelineerrorstylep (KInt (if co_fle o then 1 else b2z (var_yes x "file_line_error_style")))
    (put_global G_parsefirstlinep (KInt (b2z (var_yes x "parse_first_line")))
    (put_global G_pdfdraftmodeoption (KInt (b2z (co_draft o)))
    (put_global G_pdfdraftmodevalue (KInt (b2z (co_draft o)))
    (put_global G_dumpname (KPtr bd 0)
    (put_global G_TEXformatdefault (KPtr bf 0)
    (put_global G_formatdefaultlength (KInt (Z.of_nat (List.length fdef) - 1))
    (put_global G_shellenabledp (KInt sh)
    (put_global G_restrictedshell (KInt rs) st4))))))))))))
  end.

Definition cmain_ok (st : state) : bool := cstate st CS_cmain =? 0.

(* the bytes of TeX string s: strpool[strstart[s] .. strstart[s+1]-1] *)
Definition tex_string (st : state) (s : Z) : option (list Z) :=
  match gptr st G_strstart, gptr st G_strpool with
  | Some (sb, so), Some (pb, po) =>
    match cell_at st sb (so + s), cell_at st sb (so + s + 1) with
    | Some (KInt a), Some (KInt b) =>
      if b <? a then None else
      match read_cells (Z.to_nat (b - a)) pb (po + a) st with
      | Some ks => fold_right (fun k acc => match k, acc with KInt v, Some r => Some (v :: r) | _, _ => None end) (Some []) ks
      | None => None
      end
    | _, _ => None
    end
  | _, _ => None
  end.

(* texmfmp.c: memcpy of bytes onto the top of the string pool, unless (unsigned)(poolptr +
   len) >= (unsigned) poolsize, which sets poolptr = poolsize instead (getcreationdate,
   getfilesize, getfilemoddate) *)
Definition pool_append (st : state) (bs : list Z) : eres :=
  match gptr st G_strpool, gint st G_poolptr, gint st G_poolsize with
  | Some (pb, po), Some pp, Some ps =>
    let len := Z.of_nat (List.length bs) in
    if (pp <? 0) || (ps <? 0) then EStk (StConv "string pool: unsigned comparison of a negative value") st else
    if ps <=? pp + len then
      match gput st G_poolptr (KInt ps) with Some st1 => ok st1 | None => EStk (StBounds "poolptr") st end
    else
      match put_cells (map KInt bs) pb (po + pp) st with
      | Some st1 => match gput st1 G_poolptr (KInt (pp + len)) with Some st2 => ok st2 | None => EStk (StBounds "poolptr") st1 end
      | None => EStk (StBounds "strpool") st
      end
  | _, _, _ => EStk (StType "string pool globals") st
  end.

(* ================================================================ before the first page

   The externals that common classes and packages call before the first page is written
   (graphicx and xcolor: the colour stacks; hyperref: getmd5sum, the escape functions, the
   PDF object lists; tikz: both; microtype: matchstrings, extxnoverd, the character
   protrusion and expansion codes; newtx and glyphtounicode: deftounicode). *)

(* pdftex.h, the macros getlpcode(f, c), getrpcode, getefcode, getknbscode, getstbscode,
   getshbscode, getknbccode, getknaccode:
     (base[f] == 0 ? dflt : pdfmem[base[f] + c])
   base, pdfmem: integer arrays. f is evaluated twice; every call passes plain variables. *)
Definition font_code (st : state) (gbase dflt : Z) (args : list xarg) : eres :=
  match args with
  | [af; ac] =>
    match xint st af, xint st ac, gptr st gbase, gptr st G_pdfmem with
    | Some f, Some c, Some (bb, bo), Some (mb, mo) =>
      match cell_at st bb (bo + f) with
      | Some (KInt b) =>
        if b =? 0 then EOk (VI TI32 dflt) st else
        match cell_at st mb (mo + (b + c)) with
        | Some (KInt v) => EOk (VI TI32 v) st
        | _ => EStk (StBounds "font code: pdfmem") st
        end
      | _ => EStk (StBounds "font code: base") st
      end
    | _, _, _, _ => EStk (StType "font code arguments") st
    end
  | _ => EStk (StType "font code arity") st
  end.

(* utils.c extxnoverd (x, n, d): r = ((double) x * (double) n) / (double) d; r += 0.5 if
   r > DBL_EPSILON (2^-52), else r -= 0.5; |r| >= maxinteger (0x7FFFFFFF): pdftex_warn (not
   modelled: Stuck), NaN: the conversion is undefined (Stuck); (scaled) r truncates *)
Definition ext_xn_over_d (x n d : Z) : Stuck_or Z :=
  match float_of_int x, float_of_int n, float_of_int d, float_of_int 2147483647 with
  | Some fx, Some fn, Some fd, Some fm =>
    let r0 := PrimFloat.div (PrimFloat.mul fx fn) fd in
    let r := if PrimFloat.ltb 0x1p-52%float r0 then PrimFloat.add r0 0.5%float else PrimFloat.sub r0 0.5%float in
    if PrimFloat.leb fm r || PrimFloat.leb r (PrimFloat.opp fm)
    then Err (StExternal "extxnoverd: pdftex_warn (arithmetic: number too big)") else
    match float_trunc r with
    | Some z => if in_i32 z then Ok z else Err (StConv "extxnoverd: double to int out of range")
    | None => Err (StConv "extxnoverd: double to int of NaN")
    end
  | _, _, _, _ => Err (StConv "extxnoverd: int to double")
  end.

(* an argument of type double *)
Definition xfloat (st : state) (a : xarg) : option float :=
  match a with
  | XVal (VF f) => Some f
  | XLoc l _ _ => match read_loc st TF64 l with LdOk (VF f) => Some f | _ => None end
  | _ => None
  end.

(* cpascal.h: round(x) = zround ((double) (x)); lib/zround.c: r > 2147483647.0: 2147483647;
   r < -2147483647.0: -2147483647; r >= 0.0: (integer) (r + 0.5); else (integer) (r - 0.5).
   NaN: the last conversion is undefined (Stuck) *)
Definition zround (r : float) : Stuck_or Z :=
  match float_of_int 2147483647 with
  | None => Err (StConv "zround")
  | Some fm =>
    if PrimFloat.ltb fm r then Ok 2147483647
    else if PrimFloat.ltb r (PrimFloat.opp fm) then Ok (-2147483647)
    else match float_trunc (if PrimFloat.leb 0%float r then PrimFloat.add r 0.5%float else PrimFloat.sub r 0.5%float) with
         | Some z => if in_i32 z then Ok z else Err (StConv "zround: double to int out of range")
         | None => Err (StConv "zround: double to int of NaN")
         end
  end.

(* utils.c's colour stacks. colstacks_used is 0 until init_colorstacks, which makes stack 0
   (colstacks_first_init). Only the number of stacks is kept: what a stack holds is read by
   colorstackset, -push, -pop, -current and -skippagestart alone, and those are Stuck. *)
Definition CS_colstacks_used : Z := 19.
Definition MAX_COLORSTACKS : Z := 32768.
Definition init_colorstacks (st : state) : state :=
  if cstate st CS_colstacks_used =? 0 then set_cstate st CS_colstacks_used 1 else st.

(* utils.c escapestring, escapename, escapehex (in): each byte ch of strpool[in .. poolptr)
   is rewritten and appended to the pool. Before each byte, if (poolptr + need >= poolsize)
   { poolptr = poolsize; return; }. enc ch = (the characters appended, whether they came
   from snprintf, which also writes a NUL just after them; the next append overwrites it).
   Result: the bytes appended, reversed; poolptr; whether that NUL is still there; whether the
   pool was full *)
Fixpoint esc_loop (need : Z) (enc : Z -> list Z * bool) (ps : Z) (ins : list Z) (pp : Z) (acc : list Z) (nul : bool)
  : list Z * Z * bool * bool :=
  match ins with
  | [] => (acc, pp, nul, false)
  | ch :: r =>
    if ps <=? pp + need then (acc, pp, nul, true) else
    match enc ch with
    | ([], _) => esc_loop need enc ps r pp acc nul
    | (o, z) => esc_loop need enc ps r (pp + Z.of_nat (List.length o)) (rev_append o acc) z
    end
  end.

Definition enc_string (ch : Z) : list Z * bool :=       (* "\\%.3o"; a backslash before ( ) \ *)
  if (ch <? 33) || (126 <? ch)
  then ([92; 48 + Z.shiftr ch 6; 48 + Z.land (Z.shiftr ch 3) 7; 48 + Z.land ch 7], true)
  else if (ch =? 40) || (ch =? 41) || (ch =? 92) then ([92; ch], false) else ([ch], false).
Definition enc_name (ch : Z) : list Z * bool :=         (* "#%.2X"; NUL ignored *)
  if ch =? 0 then ([], false)
  else if (ch <=? 32) || (127 <=? ch)
          || existsb (Z.eqb ch) [35; 37; 40; 41; 47; 60; 62; 91; 93; 123; 125]
  then (35 :: hex2 ch, true) else ([ch], false).
Definition enc_hex (ch : Z) : list Z * bool := (hex2 ch, true).      (* "%.2X" *)

(* the same frame for unescapehex: need = 1; a digit is kept in `half` (a = ch << 4) until its
   pair comes; other characters are skipped; at the end a lone digit is appended without a
   check (the loop's last check left room for one byte) *)
Definition unhex_digit (ch : Z) : option Z :=
  if (48 <=? ch) && (ch <=? 57) then Some (ch - 48)
  else if (65 <=? ch) && (ch <=? 70) then Some (ch - 55)
  else if (97 <=? ch) && (ch <=? 102) then Some (ch - 87) else None.
Fixpoint unhex_loop (ps : Z) (ins : list Z) (pp : Z) (acc : list Z) (half : option Z) : list Z * Z * bool * bool :=
  match ins with
  | [] => match half with Some a => (a :: acc, pp + 1, false, false) | None => (acc, pp, false, false) end
  | ch :: r =>
    if ps <=? pp + 1 then (acc, pp, false, true) else
    match unhex_digit ch with
    | None => unhex_loop ps r pp acc half
    | Some d => match half with
                | None => unhex_loop ps r pp acc (Some (Z.shiftl d 4))
                | Some a => unhex_loop ps r (pp + 1) ((a + d) :: acc) None
                end
    end
  end.

Definition ints_of (ks : list cell) : option (list Z) :=
  fold_right (fun k acc => match k, acc with KInt v, Some r => Some (v :: r) | _, _ => None end) (Some []) ks.

Definition pool_rewrite (st : state) (args : list xarg)
    (f : Z -> list Z -> Z -> list Z * Z * bool * bool) : eres :=
  match args with
  | [a] =>
    match xint st a, gptr st G_strpool, gint st G_poolptr, gint st G_poolsize with
    | Some i, Some (pb, po), Some pp, Some ps =>
      match read_cells (Z.to_nat (pp - i)) pb (po + i) st with
      | None => EStk (StBounds "strpool") st
      | Some ks =>
        match ints_of ks with
        | None => EStk (StType "strpool") st
        | Some bs =>
          let '(racc, pp', nul, full) := f ps bs pp in
          match put_cells (map KInt (rev_append racc (if nul then [0] else []))) pb (po + pp) st with
          | None => EStk (StBounds "strpool") st
          | Some st1 => match gput st1 G_poolptr (KInt (if full then ps else pp')) with
                        | Some st2 => ok st2 | None => EStk (StBounds "poolptr") st1 end
          end
        end
      end
    | _, _, _, _ => EStk (StType "string pool globals") st
    end
  | _ => EStk (StType "pool function arity") st
  end.

(* texmfmp.c find_input_file (s): makecfilename (s) (makecstring: the string's bytes, check_buf
   (l + 1, 1 MB) else pdftex_fail; then every double quote removed, up to the first NUL, which
   ends the C string); no -output-directory;
   kpse_in_name_ok (true); kpse_find_tex = kpse_find_file (name, kpse_tex_format, true) *)
Fixpoint until_nul (l : list Z) : list Z :=
  match l with c :: r => if c =? 0 then [] else c :: until_nul r | [] => [] end.
Definition find_input_file (st : state) (s : Z) : Stuck_or (state * option (list Z)) :=
  match tex_string st s with
  | None => Err (StType "find_input_file: string")
  | Some name0 =>
    if (1048576 <? Z.of_nat (List.length name0) + 1) then Err (StExternal "makecstring: pdftex_fail on a string over 1 MB") else
    st_find_file st (filter (fun c => negb (c =? 34)) (until_nul name0)) kpse_tex_format true
  end.

(* texmfmp.c getmd5sum, after the bytes are known: poolptr + 32 >= poolsize: return, nothing
   appended and poolptr unchanged (unlike pool_append); else the 32 characters "%02X" of the
   digest *)
Definition put_md5 (st : state) (bs : list Z) : eres :=
  match gint st G_poolptr, gint st G_poolsize with
  | Some pp, Some ps => if ps <=? pp + 32 then ok st else pool_append st (flat_map hex2 (md5 bs))
  | _, _ => EStk (StType "string pool globals") st
  end.

(* avlstuff.c PdfObjTree[0 .. pdfobjtypemax = 10]: one balanced tree (avl.c, libavl) per
   object type, entries {int0, objptr}. A tree node is one block, as in C (which has a second
   one for the entry): cells int0, objptr, avl_link[0], avl_link[1] (block numbers, 0 = NULL),
   avl_balance. The root of tree t is the C-internal variable CS_objtree + t (0 = no tree or
   an empty one: avl_create is only observable by an insertion, which follows at once). *)
Definition CS_objtree : Z := 100.
Definition nget (st : state) (b i : Z) : option Z := match cell_at st b i with Some (KInt z) => Some z | _ => None end.
Definition nput (st : state) (b i z : Z) : option state := put_cell st b i (KInt z).

(* compare_info: two negative keys are string numbers (negated): by length, then by the first
   different byte; otherwise as integers *)
Fixpoint cmp_pool (n : nat) (pb i j : Z) (st : state) : option Z :=
  match n with
  | O => Some 0
  | S n' => match nget st pb i, nget st pb j with
            | Some x, Some y => if x <? y then Some (-1) else if y <? x then Some 1 else cmp_pool n' pb (i + 1) (j + 1) st
            | _, _ => None
            end
  end.
Definition compare_info (st : state) (a b : Z) : option Z :=
  if (a <? 0) && (b <? 0) then
    match gptr st G_strstart, gptr st G_strpool with
    | Some (sb, so), Some (pb, po) =>
      match nget st sb (so - a), nget st sb (so - a + 1), nget st sb (so - b), nget st sb (so - b + 1) with
      | Some asz, Some ae, Some bsz, Some be =>
        let al := ae - asz in let bl := be - bsz in
        if al <? bl then Some (-1) else if bl <? al then Some 1 else cmp_pool (Z.to_nat al) pb (po + asz) (po + bsz) st
      | _, _, _, _ => None
      end
    | _, _ => None
    end
  else Some (if a <? b then -1 else if b <? a then 1 else 0).

(* avl_find: AVL_MAX_HEIGHT is 32, so 40 steps are enough for any tree avl_probe builds *)
Fixpoint avl_find (n : nat) (b key : Z) (st : state) : option Z :=       (* objptr, or 0 *)
  match n with
  | O => None
  | S n' =>
    if b =? 0 then Some 0 else
    match nget st b 0 with
    | None => None
    | Some k => match compare_info st key k with
                | None => None
                | Some c => if c =? 0 then nget st b 1 else
                            match nget st b (if c <? 0 then 2 else 3) with Some ch => avl_find n' ch key st | None => None end
                end
    end
  end.

Local Notation "'do' x <- e ; k" := (match e with Some x => k | None => None end) (at level 200, x pattern, e at level 100, k at level 200).

(* the end of avl_probe: node y has balance -2 (sd = -1) or +2 (sd = 1). x = the child on the
   heavy side (link hs; ls = the other link). x.balance = sd: one rotation; else x.balance =
   -sd: w = x's child on the other side, two rotations. Result: the new root w *)
Definition avl_rotate (y sd : Z) (st : state) : option (state * Z) :=
  let hs := if sd <? 0 then 2 else 3 in let ls := if sd <? 0 then 3 else 2 in
  do x <- nget st y hs ; do xb <- nget st x 4 ;
  if xb =? sd then
    do t <- nget st x ls ; do s1 <- nput st y hs t ; do s2 <- nput s1 x ls y ;
    do s3 <- nput s2 x 4 0 ; do s4 <- nput s3 y 4 0 ; Some (s4, x)
  else if xb =? - sd then
    do w <- nget st x ls ; do t1 <- nget st w hs ; do t2 <- nget st w ls ; do wb <- nget st w 4 ;
    do s1 <- nput st x ls t1 ; do s2 <- nput s1 w hs x ; do s3 <- nput s2 y hs t2 ; do s4 <- nput s3 w ls y ;
    do s5 <- nput s4 x 4 (if wb =? - sd then sd else 0) ;
    do s6 <- nput s5 y 4 (if wb =? sd then - sd else 0) ;
    do s7 <- nput s6 w 4 0 ; Some (s7, w)
  else None.                                             (* C: assert *)

(* avl_probe (tree, {key, obj}) from node b: (the subtree's root after it, whether the subtree
   grew). An equal entry is left as it is. libavl changes balances from the last node with a
   non-zero balance down and rotates there; going back up from the new node and stopping where
   a balance becomes 0 or a rotation is done changes the same nodes in the same way. *)
Fixpoint avl_probe (n : nat) (b key obj : Z) (st : state) : option (state * Z * bool) :=
  match n with
  | O => None
  | S n' =>
    if b =? 0 then
      do (st1, nb) <- alloc_cells [KInt key; KInt obj; KInt 0; KInt 0; KInt 0] st ; Some (st1, nb, true)
    else
      do k <- nget st b 0 ; do c <- compare_info st key k ;
      if c =? 0 then Some (st, b, false) else
      let side := if c <? 0 then 2 else 3 in
      do ch <- nget st b side ;
      do (st1, ch', grew) <- avl_probe n' ch key obj st ;
      do st2 <- (if ch' =? ch then Some st1 else nput st1 b side ch') ;
      if negb grew then Some (st2, b, false) else
      do b0 <- nget st2 b 4 ;
      let nb := b0 + (if c <? 0 then -1 else 1) in
      do st3 <- nput st2 b 4 nb ;
      if nb =? 0 then Some (st3, b, false)
      else if (nb =? 1) || (nb =? -1) then Some (st3, b, true)
      else do (st4, w) <- avl_rotate b (Z.sgn nb) st3 ; Some (st4, w, false)
  end.

(* tounicode.c deftounicode (glyph, unistr): p = unistr without its leading blanks, l its
   length without the trailing ones; its characters must be upper-case hexadecimal digits or
   blanks. An empty or bad value, an empty name and ".notdef" give pdftex_warn (Stuck). With no
   blank inside, the value ("%lX") must be <= 10FFFF, else pdftex_warn (Stuck). The entry then
   goes into glyph_unicode_tree. The model does not keep it: the tree is read only by the
   PDF writer (Stuck) and by dumptounicode, which is Stuck once this flag is set. *)
Definition CS_tounicode_defs : Z := 20.
Fixpoint drop_blanks (s : list Z) : list Z := match s with 32 :: r => drop_blanks r | _ => s end.
Definition is_Xdigit (c : Z) : bool := is_digit c || ((65 <=? c) && (c <=? 70)).
Definition tounicode_ok (glyph unistr : list Z) : bool :=
  let v := rev' (drop_blanks (rev' (drop_blanks unistr))) in
  negb (list_eq_dec_bool glyph []) && negb (list_eq_dec_bool glyph (bytes_of_string ".notdef"))
  && negb (list_eq_dec_bool v []) && forallb (fun c => (c =? 32) || is_Xdigit c) v
  && (existsb (Z.eqb 32) v
      || (fold_left (fun a c => a * 16 + match unhex_digit c with Some d => d | None => 0 end) v 0 <=? 1114111)).

(* the model; callp calls back into the translated program *)
Definition string_of_bytes (bs : list Z) : string :=
  string_of_list_ascii (map (fun z => Ascii.ascii_of_nat (Z.to_nat z)) bs).

Definition ext (callp : Z -> list cell -> state -> eres) (x : Z) (args : list xarg) (st : state) : eres :=
  (* C main not modelled for this command line: the first external (setupboundvariable, the
     first statement of mainbody that is not an assignment) reports why *)
  let cm := cstate st CS_cmain in
  if negb (cm =? 0) then EStk (StExternal (match cstring 100000 cm 0 st with
                                            | Some bs => string_of_bytes bs | None => "C main" end)) st else
  (* lib/setupvar.c setupboundvariable (integer *var, const_string var_name, integer dflt):
     *var = dflt; if kpse_var_value(var_name) is set: atoi; if (conf_val < 0 ||
     (conf_val == 0 && dflt > 0)) warn on stderr and keep dflt, else *var = conf_val *)
  if x =? X_setupboundvariable then
    match args with
    | [pa; na; da] =>
      match xptr st pa, xstring st na, xint st da with
      | Some (VP b o), Some name, Some dflt =>
        let put v := match put_cell st b o (KInt v) with Some st' => ok st' | None => EStk (StBounds "setupboundvariable") st end in
        match lookup_bytes name (io_kpse (st_io st)) with
        | None => put dflt
        | Some e =>
          match c_atoi e with
          | None => EStk (StConv "setupboundvariable: atoi of a value outside int") st
          | Some c => if (c <? 0) || ((c =? 0) && (0 <? dflt))
                      then EStk (StExternal "setupboundvariable: bad value warning not modelled") st
                      else put c
          end
        end
      | _, _, _ => EStk (StType "setupboundvariable arguments") st
      end
    | _ => EStk (StType "setupboundvariable arity") st
    end
  (* the standard streams: cpascal.h input/output are stdin/stdout; stderr *)
  else if x =? X_stdout then EOk (VFile H_stdout) st
  else if x =? X_stderr then EOk (VFile H_stderr) st
  else if x =? X_stdin then EOk (VFile H_stdin) st
  (* cpascal.h / C library: fflush(stdout) and friends change no modelled state *)
  else if x =? X_fflush then ok st
  (* texmfmp.c init_start_time, above *)
  else if x =? X_initstarttime then init_start_time st
  (* texmfmp.h inputln(stream, flag) = input_line(stream): the terminal or an input file *)
  else if x =? X_inputln then
    match args with
    | a :: _ => match xfile st a with
                | Some (VFile h) => input_line_h st h
                | _ => EStk (StType "inputln: not an open stream") st
                end
    | _ => EStk (StType "inputln arity") st
    end
  (* texmfmp.c topenin (not XeTeX): buffer[first] = 0; when arguments remain after the
     options (optind < argc), each one's bytes and a space go to buffer[k++] from k = first,
     then buffer[k] = 0, and argc = 0 (a second call copies nothing); last runs to the first
     NUL (argument bytes are never NUL), then back over trailing IS_SPC_OR_EOL bytes (space,
     CR, LF); buffer[first..last-1] go through xord. A copy beyond the buffer is undefined
     behaviour: Stuck (put_cells) *)
  else if x =? X_topenin then
    match gint st G_first, gptr st G_buffer with
    | Some first, Some (bb, bo) =>
      let rest := if cstate st CS_topenin_done =? 1 then [] else
                  match parse_opts (io_argv (st_io st)) copts0 with KOk o => co_rest o | KStk _ => [] end in
      let bytes := flat_map (fun a => a ++ [32]) rest in
      match put_cells (map KInt (bytes ++ [0])) bb (bo + first) st with
      | None => EStk (StBounds "topenin") st
      | Some st1 =>
        let st2 := match rest with [] => st1 | _ => set_cstate st1 CS_topenin_done 1 end in
        let fix trim (l : list Z) : list Z :=
          match l with c :: r => if (c =? 32) || (c =? 13) || (c =? 10) then trim r else l | [] => [] end in
        let kept := rev' (trim (rev' bytes)) in
        let last := first + Z.of_nat (List.length kept) in
        match map_xord (List.length kept) bb bo first G_xord st2 with
        | None => EStk (StBounds "topenin xord") st2
        | Some st3 => match gput st3 G_last (KInt last) with
                      | Some st4 => ok st4
                      | None => EStk (StBounds "topenin last") st3 end
        end
      end
    | _, _ => EStk (StType "topenin globals") st
    end
  else if x =? X_loadpoolstrings then
    match args with
    | [a] => match xint st a with
             | Some spare => load_pool callp PoolData.pool_strings 0 spare 0 st
             | None => EStk (StType "loadpoolstrings argument") st end
    | _ => EStk (StType "loadpoolstrings arity") st
    end
  (* texmfmp.h dateandtime(i,j,k,l) = get_date_and_time(&i,&j,&k,&l):
     getenv("FORCE_SOURCE_DATE") STREQ "1" (exactly the bytes "1"): init_start_time(),
     gmtime(&start_time), FORCE_SOURCE_DATE_set = true; start_time from time(NULL) (no
     SOURCE_DATE_EPOCH) is the real clock: Stuck. Otherwise localtime(time(NULL)): the real
     clock and the time zone, a nondeterministic input (O-5): Stuck. (It also installs a
     SIGINT handler; the environment class delivers no signals.) *)
  else if x =? X_dateandtime then
    match c_getenv st "FORCE_SOURCE_DATE", args with
    | Some [49], [a1; a2; a3; a4] =>
      match init_start_time st with
      | EOk _ st1 =>
        if cstate st1 CS_start_time_kind =? 1
        then put_gmtime (set_cstate st1 CS_force_source_date_set 1) (cstate st1 CS_start_time) a1 a2 a3 a4
        else EStk (StExternal "dateandtime: FORCE_SOURCE_DATE=1 without SOURCE_DATE_EPOCH: gmtime(time(NULL)), the real clock") st1
      | r => r
      end
    | Some [49], _ => EStk (StType "dateandtime arity") st
    | _, _ => EStk (StExternal "dateandtime: localtime(time(NULL)), the real clock and time zone (O-5)") st
    end
  (* texmfmp.c get_seconds_and_micros: gettimeofday(&tv, NULL); *seconds = tv.tv_sec;
     *micros = tv.tv_usec. The real clock is nondeterministic, so its readings are an
     explicit input of the run (Values.io_clock, consumed in call order) and part of the
     run's identity; with none left the run is Stuck. tv_sec (time_t) to integer is
     implementation-defined outside int (after 2038-01-19): Stuck *)
  else if x =? X_secondsandmicros then
    match io_clock (st_io st), args with
    | (sec, usec) :: rest, [a1; a2] =>
      if negb (in_i32 sec) then EStk (StConv "gettimeofday tv_sec to integer") st
      else if negb (in_range 0 999999 usec) then EStk (StType "a clock reading with tv_usec outside [0, 999999]") st
      else
      let st0 := set_io st (io_set_clock (st_io st) rest) in
      match put_int_at st0 a1 sec with
      | Some s1 => match put_int_at s1 a2 usec with Some s2 => ok s2 | None => EStk (StType "secondsandmicros") s1 end
      | None => EStk (StType "secondsandmicros") st0
      end
    | [], _ => EStk (StExternal "gettimeofday: no clock reading supplied (the clock is an input of the run)") st
    | _, _ => EStk (StType "secondsandmicros arity") st
    end
  (* mapfile.c pdfinitmapfile (const char *map_name): records the default map file in
     mapfile.c's own queue (mitem); nothing the program reads. That queue is C-internal
     state this model does not keep, so every external that consults it (pdfmapfile,
     pdfmapline, font embedding at shipout) is Stuck until it is modelled *)
  else if x =? X_pdfinitmapfile then ok st
  (* synctex.c synctexinitcommand -> _synctex_read_command_line_option: one shot; with
     synctex_options (= synctexoption) == SYNCTEX_NO_OPTION (INT_MAX, set by C main):
     SYNCTEX_VALUE = zeqtb[synctexoffset].cint = 0. Any other option value, and a second
     call (the one-shot flag is C-internal state not kept here), are not modelled *)
  else if x =? X_synctexinitcommand then
    if cstate st CS_synctex_option_read =? 1 then ok st else
    match gint st G_synctexoption, gint st G_synctexoffset, gptr st G_zeqtb with
    | Some 2147483647, Some off, Some (b, o) =>
      match write_loc st CI32 (mkloc b (o + off) (Some (4, 4, SkS))) (VI TI32 0) with
      | WOk st' => ok (set_cstate st' CS_synctex_option_read 1) | WStk s0 => EStk s0 st end
    | _, _, _ => EStk (StExternal "synctexinitcommand with a -synctex option") st
    end
  (* utils.c makepdftexbanner: once (static flag): pdftexbanner =
     maketexstring("%s%s %s" of ptexbanner, versionstring, kpathsea_version_string) *)
  else if x =? X_makepdftexbanner then
    if cstate st CS_pdftexbanner_init =? 1 then ok st else
    match xstring st (XLoc (mkloc G_versionstring 0 None) CPTR 1) with
    | Some vs =>
      match maketexstring callp (ptexbanner ++ vs ++ [32] ++ kpathsea_version_string) st with
      | EOk (VI _ sn) st1 => match gput st1 G_pdftexbanner (KInt sn) with
                             | Some st2 => ok (set_cstate st2 CS_pdftexbanner_init 1)
                             | None => EStk (StBounds "makepdftexbanner") st1 end
      | EOk _ st1 => EStk (StType "makepdftexbanner") st1
      | r => r
      end
    | None => EStk (StType "versionstring") st
    end
  (* texmfmp.c getjobname (strnumber name): with c_job_name (-jobname), maketexstring of it
     (a new string at every call); else the argument *)
  else if x =? X_getjobname then
    match args with
    | [a] => match xint st a with
             | Some n => let jb := cstate st CS_jobname in
                         if jb =? 0 then EOk (VI TI32 n) st else
                         match cstring 100000 jb 0 st with
                         | Some bs => maketexstring callp bs st
                         | None => EStk (StType "c_job_name") st
                         end
             | None => EStk (StType "getjobname") st end
    | _ => EStk (StType "getjobname arity") st
    end
  (* openclose.c recorder_change_filename: returns at once, the recorder being off
     (no -recorder on the command line) *)
  else if x =? X_recorderchangefilename then
    if argv_measured st then ok st else EStk (StExternal "recorderchangefilename: a command line other than the measured one") st
  (* cpascal.h stringcast(x) ((string) (x)): a cast *)
  else if x =? X_stringcast then
    match args with
    | [XVal v] => EOk v st
    | [XLoc l _ _] => match read_loc st TPTR l with LdOk v => EOk v st | LdStuck s0 => EStk s0 st end
    | _ => EStk (StType "stringcast") st
    end
  (* texmfmp.h aopenout(f) = open_out_or_pipe(&f, "w"): a name starting with '|' is a pipe
     (with shell escape; not modelled); otherwise openclose.c open_output: no
     -output-directory on this command line, fopen(nameoffile+1, "w") in the working
     directory: writable_name says which names the model accepts. The file is then empty.
     fopen's failure modes (permissions, a full disk) are outside the environment
     class *)
  else if x =? X_aopenout then
    match args, gptr st G_nameoffile, gint st G_shellenabledp with
    | [XLoc l _ _], Some (nb, no), Some sh =>
      match cstring 100000 nb (no + 1) st with
      | Some name =>
        if (negb (sh =? 0)) && match name with 124 :: _ => true | _ => false end
        then EStk (StExternal "aopenout of a pipe") st else
        if negb (argv_measured st) then EStk (StExternal "aopenout: a command line other than the measured one") st else
        if negb (writable_name st name) then EStk (StExternal "aopenout: a name outside the working directory, or a file already written or still open (not modelled)") st else
        let x0 := st_io st in
        let h := io_next_handle x0 in
        let st1 := set_io st (io_set_files x0 ((h, name) :: io_files x0) (h + 1)) in
        match write_loc st1 CFILE l (VFile h) with
        | WOk st2 => EOk (VI TI32 1) st2
        | WStk s0 => EStk s0 st1
        end
      | None => EStk (StType "aopenout name") st
      end
    | _, _, _ => EStk (StType "aopenout arguments") st
    end
  (* cpascal.h libcfree = free: free(NULL) does nothing; a block allocated by xmalloc is
     released (the model empties it, so a later access is Stuck: use after free); freeing
     anything else is undefined: Stuck *)
  else if x =? X_libcfree then
    match args with
    | [a] => match xptr st a with
             | Some VN => ok st
             | Some (VP b 0) => if (nglobals_strings_end <=? b) && (b <? frame_base) then ok (hput st b empty_block)
                                else EStk (StOther "free of a non-heap object") st
             | _ => EStk (StOther "free of a pointer inside a block") st
             end
    | _ => EStk (StType "libcfree arity") st
    end
  (* cpascal.h ISDIRSEP = IS_DIR_SEP; kpathsea/c-pathch.h on Unix: (ch) == DIR_SEP, '/' *)
  else if x =? X_ISDIRSEP then
    match args with
    | [a] => match xint st a with Some c => EOk (VI TI32 (if c =? 47 then 1 else 0)) st
                                  | None => EStk (StType "ISDIRSEP") st end
    | _ => EStk (StType "ISDIRSEP arity") st
    end
  (* synctex.c synctexterminate (boolean log_opened): with SyncTeX off (SYNCTEX_FILE NULL)
     it only remove()s <log name minus extension>.synctex and .synctex.gz from the
     working directory. The model's file system starts empty and nothing here creates
     such names, so there is nothing to remove; a non-empty file system is not modelled *)
  else if x =? X_synctexterminate then
    (* the names it removes are <the log name without its extension>.synctex and
       .synctex.gz in the working directory: nothing happens when no entry of the working
       directory (the snapshot's and this run's) ends so; otherwise not modelled *)
    let bad n := ends_with (bytes_of_string ".synctex") n || ends_with (bytes_of_string ".synctex.gz") n in
    match read_dir (kenv_of st) true (io_cwd (st_io st)) with
    | KOk (Some l) => if existsb bad l then EStk (StExternal "synctexterminate: a .synctex file to remove (not modelled)") st else ok st
    | KOk None => EStk (StExternal "synctexterminate: the working directory is not a directory") st
    | KStk m => EStk (StExternal m) st
    end
  (* texmfmp.h aclose(f) = close_file_or_pipe(f) (and bclose = aclose): not a pipe (none
     was opened), so openclose.c close_file: NULL -> nothing; else fclose. A written file
     keeps the bytes written to its handle (io_out); an input stream is released (io_in, its
     end-of-file indicator). An fclose failure (perror) is outside the environment class *)
  else if (x =? X_aclose) || (x =? X_bclose) then
    match args with
    | [a] => match xfile st a with
             | Some VN => ok st
             | Some (VFile h) =>
               let x0 := st_io st in
               ok (set_io st (io_set_eof (io_set_in x0 (drop_in h (io_in x0))) (filter (fun e => negb (e =? h)) (io_eof x0))))
             | _ => EStk (StType "aclose") st end
    | _ => EStk (StType "aclose arity") st
    end
  else if x =? X_uexit then
    match args with [a] => match xint st a with Some c => EHalt c st | None => EStk (StType "uexit") st end
               | _ => EStk (StType "uexit arity") st end
  (* cpascal.h ucharcast(x) ((unsigned char) (x)): conversion to unsigned char, modulo 256
     (C11 6.3.1.3), then promoted to int *)
  else if x =? X_ucharcast then
    match args with
    | [a] => match xint st a with Some z => EOk (VI TI32 (Z.modulo z 256)) st
                                | None => EStk (StType "ucharcast") st end
    | _ => EStk (StType "ucharcast arity") st
    end
  (* C strlen(s): the number of bytes before the NUL, as size_t (the translator types it
     as a 64-bit integer) *)
  else if x =? X_strlen then
    match args with
    | [a] => match xstring st a with Some b => EOk (VI TI64 (Z.of_nat (List.length b))) st
                                   | None => EStk (StType "strlen") st end
    | _ => EStk (StType "strlen arity") st
    end
  (* C strcpy(d, s): the bytes of s and its NUL to d's cells; d is returned. Overlapping
     objects are undefined: here, the same block is Stuck *)
  else if x =? X_strcpy then
    match args with
    | [d; s0] => match xptr st d, xstring st s0, xptr st s0 with
                 | Some (VP db dofs), Some b, Some (VP sb _) =>
                   if db =? sb then EStk (StOther "strcpy within one object") st else
                   match put_cells (map KInt (b ++ [0])) db dofs st with
                   | Some st1 => EOk (VP db dofs) st1
                   | None => EStk (StBounds "strcpy") st
                   end
                 | _, _, _ => EStk (StType "strcpy arguments") st
                 end
    | _ => EStk (StType "strcpy arity") st
    end
  (* texmfmp.c getcreationdate: initstarttime() (already run at start-up: a no-op); len =
     strlen(start_time_str); if (unsigned)(poolptr + len) >= (unsigned) poolsize then
     poolptr = poolsize and return; else memcpy into strpool at poolptr, poolptr += len *)
  else if x =? X_getcreationdate then
    if negb (cstate st CS_start_time_set =? 1) then EStk (StExternal "getcreationdate before initstarttime (not modelled)") st else
    match start_time_str st, gptr st G_strpool, gint st G_poolptr, gint st G_poolsize with
    | Some str, Some (pb, po), Some pp, Some ps =>
      let len := Z.of_nat (List.length str) in
      if (pp <? 0) || (ps <? 0) then EStk (StConv "getcreationdate: unsigned comparison of a negative value") st else
      if ps <=? pp + len then
        match gput st G_poolptr (KInt ps) with Some st1 => ok st1 | None => EStk (StBounds "getcreationdate") st end
      else
        match put_cells (map KInt str) pb (po + pp) st with
        | Some st1 => match gput st1 G_poolptr (KInt (pp + len)) with Some st2 => ok st2 | None => EStk (StBounds "getcreationdate") st1 end
        | None => EStk (StBounds "getcreationdate") st
        end
    | None, _, _, _ => EStk (StExternal "getcreationdate: start_time_str of the real clock (localtime)") st
    | _, _, _, _ => EStk (StType "getcreationdate globals") st
    end
  (* ---- spike H.3: the format file (see wopenin and do_undump above) ---- *)
  else if x =? X_wopenin then
    match args with [a] => wopenin st a | _ => EStk (StType "wopenin arity") st end
  else if x =? X_wopenout then
    match args with [a] => open_output "wopenout" st a | _ => EStk (StType "wopenout arity") st end
  (* texmfmp.h wclose(f) = gzclose(f): a read stream is dropped; a written one keeps its
     bytes; gzclose(NULL) is an error return, no effect *)
  else if x =? X_wclose then
    match args with
    | [XLoc l _ _] => match read_loc st TFILE l with
                      | LdOk (VFile h) => ok (set_io st (io_set_in (st_io st) (drop_in h (io_in (st_io st)))))
                      | LdOk VN => ok st
                      | _ => EStk (StType "wclose") st end
    | _ => EStk (StType "wclose arity") st
    end
  (* texmfmp.h undumpthings(base, len) = do_undump(&base (as a char pointer), sizeof (base), len, fmtfile);
     undumpint = undumphh = generic_undump(x) = undumpthings(x, 1) (REGFIX is not defined) *)
  else if x =? X_undumpthings then
    match args with
    | [b; n] => match xint st n with Some len => undump_result (do_undump st b len) st
                                   | None => EStk (StType "undumpthings length") st end
    | _ => EStk (StType "undumpthings arity") st
    end
  else if (x =? X_undumpint) || (x =? X_undumphh) then
    match args with [b] => undump_result (do_undump st b 1) st | _ => EStk (StType "undump arity") st end
  (* texmfmp.h undumpcheckedthings(low, high, base, len): undumpthings, then FATAL5 if an
     item is < low or > high (not modelled: Stuck); undumpuppercheckthings(high, base, len)
     the same with no lower bound *)
  else if x =? X_undumpcheckedthings then
    match args with
    | [lo; hi; b; n] =>
      match xint st lo, xint st hi, xint st n with
      | Some lo', Some hi', Some len =>
        match do_undump st b len with
        | Ok (st1, ks) => if all_in_range lo' hi' ks then ok st1
                          else EStk (StExternal "undumpcheckedthings: FATAL on an item out of range (not modelled)") st1
        | Err s0 => EStk s0 st
        end
      | _, _, _ => EStk (StType "undumpcheckedthings") st
      end
    | _ => EStk (StType "undumpcheckedthings arity") st
    end
  else if x =? X_undumpuppercheckthings then
    match args with
    | [hi; b; n] =>
      match xint st hi, xint st n with
      | Some hi', Some len =>
        match do_undump st b len with
        | Ok (st1, ks) => if all_in_range (- two64) hi' ks then ok st1
                          else EStk (StExternal "undumpuppercheckthings: FATAL on an item out of range (not modelled)") st1
        | Err s0 => EStk s0 st
        end
      | _, _ => EStk (StType "undumpuppercheckthings") st
      end
    | _ => EStk (StType "undumpuppercheckthings arity") st
    end
  (* texmfmp.h dumpthings(base, len) = do_dump(&base (as a char pointer), sizeof (base), len, fmtfile);
     dumphh = generic_dump(x) = dumpthings(x, 1) *)
  else if x =? X_dumpthings then
    match args with
    | [b; n] => match xint st n with
                | Some len => match do_dump st b len with Ok st1 => ok st1 | Err s0 => EStk s0 st end
                | None => EStk (StType "dumpthings length") st end
    | _ => EStk (StType "dumpthings arity") st
    end
  else if x =? X_dumphh then
    match args with
    | [b] => match do_dump st b 1 with Ok st1 => ok st1 | Err s0 => EStk s0 st end
    | _ => EStk (StType "dumphh arity") st
    end
  (* texmfmp.h dumpint(x): integer x_val = (x); generic_dump(x_val): 4 bytes; a value
     outside int is an implementation-defined conversion: Stuck *)
  else if x =? X_dumpint then
    match args, gfile st G_fmtfile with
    | [a], Some h => match xint st a with
                     | Some z => if in_i32 z then ok (emit_handle h (be_bytes 4 (Z.modulo z two32) []) st)
                                 else EStk (StConv "dumpint: to integer") st
                     | None => EStk (StType "dumpint") st end
    | _, _ => EStk (StType "dumpint arguments") st
    end
  (* writeimg.c undumpimagemeta(major, minor, inclusion level): undumpinteger(image_limit);
     image_array = xtalloc(image_limit, image_entry); undumpinteger(cur_image); then one
     record per image, each re-read from its file: with images, not modelled (Stuck) *)
  else if x =? X_undumpimagemeta then
    match gfile st G_fmtfile with
    | Some h =>
      match lookup_in h (io_in (st_io st)) with
      | Some bs =>
        match take 4 bs with
        | Some (b1, r1) =>
          let lim := signed_of 32 (be_value b1 0) in
          match take 4 r1 with
          | Some (b2, r2) =>
            if negb (be_value b2 0 =? 0) then EStk (StExternal "undumpimagemeta: a format with images (not modelled)") st
            else if (lim <? 0) || (Z.shiftl 1 20 <? lim) then EStk (StExternal "undumpimagemeta: image_limit outside the modelled range") st
            else ok (set_cstate (set_io st (io_set_in (st_io st) (set_in h r2 (io_in (st_io st))))) CS_image_limit lim)
          | None => EStk (StExternal "do_undump: FATAL (short format file, not modelled)") st
          end
        | None => EStk (StExternal "do_undump: FATAL (short format file, not modelled)") st
        end
      | None => EStk (StType "undumpimagemeta stream") st
      end
    | None => EStk (StType "undumpimagemeta fmtfile") st
    end
  (* writeimg.c dumpimagemeta: dumpinteger(image_limit); cur_image = image_ptr - image_array
     (0: no image was ever read, since every external that reads one is Stuck) *)
  else if x =? X_dumpimagemeta then
    match gfile st G_fmtfile with
    | Some h => ok (emit_handle h (be_bytes 4 (Z.modulo (cstate st CS_image_limit) two32) [] ++ [0; 0; 0; 0]) st)
    | None => EStk (StType "dumpimagemeta fmtfile") st
    end
  (* tounicode.c undumptounicode: generic_undump(remaining); 0: return; else an AVL tree
     (not modelled: Stuck) *)
  else if x =? X_undumptounicode then
    match gfile st G_fmtfile with
    | Some h =>
      match lookup_in h (io_in (st_io st)) with
      | Some bs => match take 4 bs with
                   | Some (b1, r1) =>
                     let cnt := signed_of 32 (be_value b1 0) in
                     let st1 := set_io st (io_set_in (st_io st) (set_in h r1 (io_in (st_io st)))) in
                     if cnt =? 0 then ok st1
                     else if (cnt <? 0) || negb (cstate st CS_tounicode_tree =? 0) || negb (cstate st CS_tounicode_defs =? 0) || (Z.shiftl 1 20 <? cnt)
                     then EStk (StExternal "undumptounicode: a negative count, a second tree, or more than 2^20 records (not modelled)") st
                     else
                     match parse_tounicode (Z.to_nat cnt) r1 None [] with
                     | None => EStk (StExternal "undumptounicode: a record not modelled (NULL string, inner NUL, names not strictly increasing, short file)") st
                     | Some (racc, rest) =>
                       let raw := rev' racc in
                       match alloc_cells (map KInt raw) st with
                       | None => EStk (StOther "heap blocks exhausted") st
                       | Some (st2, b) =>
                         let st3 := set_io st2 (io_set_in (st_io st2) (set_in h rest (io_in (st_io st2)))) in
                         ok (set_cstate (set_cstate (set_cstate st3 CS_tounicode_tree b) CS_tounicode_count cnt)
                                        CS_tounicode_len (Z.of_nat (List.length raw)))
                       end
                     end
                   | None => EStk (StExternal "do_undump: FATAL (short format file, not modelled)") st end
      | None => EStk (StType "undumptounicode stream") st
      end
    | None => EStk (StType "undumptounicode fmtfile") st
    end
  (* tounicode.c dumptounicode: NULL tree: count 0; else avl_count and each record in order
     (the undumped records, kept in that order, see parse_tounicode; after a deftounicode,
     whose entry is not kept: Stuck) *)
  else if x =? X_dumptounicode then
    if negb (cstate st CS_tounicode_defs =? 0) then EStk (StExternal "dumptounicode after deftounicode (not modelled)") st else
    match gfile st G_fmtfile with
    | Some h =>
      let b := cstate st CS_tounicode_tree in
      if b =? 0 then ok (emit_handle h [0; 0; 0; 0] st) else
      match read_cells (Z.to_nat (cstate st CS_tounicode_len)) b 0 st with
      | Some ks =>
        match fold_right (fun k acc => match k, acc with KInt v, Some r => Some (v :: r) | _, _ => None end) (Some []) ks with
        | Some raw => ok (emit_handle h (be_bytes 4 (cstate st CS_tounicode_count) [] ++ raw) st)
        | None => EStk (StType "dumptounicode records") st
        end
      | None => EStk (StBounds "dumptounicode") st
      end
    | None => EStk (StType "dumptounicode fmtfile") st
    end
  (* ---- boundary step: file input (see open_input and Kpse.v) ---- *)
  (* tex-file.c kpse_in_name_ok = kpathsea_name_ok (fname, "openin_any", "a", ok_reading,
     false, false): "As of 2026, if ACTION is ok_reading, we simply return true" -- before
     reading openin_any or anything else *)
  else if x =? X_kpseinnameok then
    match args with [_] => EOk (VI TI32 1) st | _ => EStk (StType "kpseinnameok arity") st end
  (* texmfmp.h kpsetexformat = kpse_tex_format (types.h: 26) *)
  else if x =? X_kpsetexformat then EOk (VI TI32 kpse_tex_format) st
  (* texmfmp.h aopenin(f, p) = open_in_or_pipe (&f, p, "rb"): a name starting with '|' is a
     pipe when shell escape is enabled (runpopen: not modelled); else open_input *)
  else if x =? X_aopenin then
    match args, gptr st G_nameoffile, gint st G_shellenabledp with
    | [XLoc l CFILE _; fa], Some (nb, no), Some sh =>
      match xint st fa, cell_at st nb (no + 1) with
      | Some fmt, Some (KInt c) =>
        if negb (sh =? 0) && (c =? 124) then EStk (StExternal "aopenin of a pipe (runpopen)") st
        else if fmt <? 0 then EStk (StExternal "open_input with a negative format (fopen without a path)") st
        else open_input st l fmt false
      | Some fmt, Some KUndef => EStk StUninit st
      | _, _ => EStk (StType "aopenin arguments") st
      end
    | _, _, _ => EStk (StType "aopenin arguments") st
    end
  (* texmfmp.h bopenin(f) = open_input (&f, kpse_tfm_format, "rb") *)
  else if x =? X_bopenin then
    match args with [XLoc l CFILE _] => open_input st l kpse_tfm_format false | _ => EStk (StType "bopenin arguments") st end
  (* texmfmp.c makefullnamestring: maketexstring (fullnameoffile); NULL or "" gives
     getnullstr () (utils.c maketexstring) *)
  else if x =? X_makefullnamestring then
    let fb := cstate st CS_fullnameoffile in
    if fb =? 0 then maketexstring callp [] st else
    match cstring 100000 fb 0 st with
    | Some bs => maketexstring callp bs st
    | None => EStk (StType "fullnameoffile") st
    end
  (* synctex.c synctexstartinput (above, curinput_synctextag) *)
  else if x =? X_synctexstartinput then
    let st0 := if cstate st CS_synctex_option_read =? 1 then KOk st else
               match gint st G_synctexoption, gint st G_synctexoffset, gptr st G_zeqtb with
               | Some 2147483647, Some off, Some (b, o) =>
                 match write_loc st CI32 (mkloc b (o + off) (Some (4, 4, SkS))) (VI TI32 0) with
                 | WOk st' => KOk (set_cstate st' CS_synctex_option_read 1) | WStk _ => KStk "synctex option" end
               | _, _, _ => KStk "synctexstartinput with a -synctex option" end in
    match st0 with
    | KStk m => EStk (StExternal m) st
    | KOk st1 =>
      if cstate st1 CS_synctex_off =? 1 then ok st1 else
      let n := cstate st1 CS_synctex_tag_counter in
      if n =? 4294967295 then EStk (StExternal "synctex_tag_counter at UINT_MAX") st1 else
      let st2 := set_cstate st1 CS_synctex_tag_counter (n + 1) in
      match write_loc st2 CI32 curinput_synctextag (VI TI32 (n + 1)) with
      | WStk s0 => EStk s0 st2
      | WOk st3 =>
        if n + 1 =? 1 then ok st3 else
        match synctex_value st3 with
        | Some 0 => ok st3
        | Some _ => EStk (StExternal "synctex_dot_open with \synctex non-zero (a .synctex file: not modelled)") st3
        | None => EStk (StType "SYNCTEX_VALUE") st3
        end
      end
    end
  (* C getc(f) on an input stream (the TFM file): the next byte, or EOF = -1 *)
  else if x =? X_getc then
    match args with
    | [a] => match xfile st a with
             | Some (VFile h) => match getc_h st h with Ok (st1, c) => EOk (VI TI32 c) st1 | Err s0 => EStk s0 st end
             | _ => EStk (StType "getc: not an open stream") st
             end
    | _ => EStk (StType "getc arity") st
    end
  (* C feof(f): the stream's end-of-file indicator *)
  else if x =? X_feof then
    match args with
    | [a] => match xfile st a with
             | Some (VFile h) => if existsb (fun e => e =? h) (io_eof (st_io st)) then EOk (VI TI32 1) st else EOk (VI TI32 0) st
             | _ => EStk (StType "feof: not an open stream") st
             end
    | _ => EStk (StType "feof arity") st
    end
  (* lib/eofeoln.c eof (FILE *file): NULL: true; feof: true; getc = EOF (which sets the
     indicator): true; else ungetc (the byte goes back) and false *)
  else if x =? X_eof then
    match args with
    | [a] => match xfile st a with
             | Some VN => EOk (VI TI32 1) st
             | Some (VFile h) =>
               if existsb (fun e => e =? h) (io_eof (st_io st)) then EOk (VI TI32 1) st else
               match lookup_in h (io_in (st_io st)) with
               | Some [] => EOk (VI TI32 1) (set_eof st h)
               | Some _ => EOk (VI TI32 0) st
               | None => EStk (StExternal "eof on a stream that is not an open input stream") st
               end
             | _ => EStk (StType "eof: not a stream") st
             end
    | _ => EStk (StType "eof arity") st
    end
  (* tex-file.c kpse_out_name_ok = kpathsea_name_ok (fname, "openout_any", "p",
     ok_writing, false, false) (Kpse.out_name_ok); when it fails, C writes "\n%s: Not %s %s
     (%s = %s; %sextended check).\n" with kpse->invocation_name (argv[0] as given, io_argv0),
     "writing to", the name, "openout_any", its value, "no " *)
  else if x =? X_kpseoutnameok then
    if negb (argv_measured st) then EStk (StExternal "kpseoutnameok: a command line other than the measured one (invocation name)") st else
    match args with
    | [a] => match xstring st a with
             | Some fname =>
               match out_name_ok (kenv_of st) (c_getenv st "TEXMF_OUTPUT_DIRECTORY") fname with
               | KStk m => EStk (StExternal m) st
               | KOk true => EOk (VI TI32 1) st
               | KOk false =>
                 let choice := match lookup_bytes (bytes_of_string "openout_any") (io_kpse (st_io st)) with Some v => v | None => [112] end in
                 EOk (VI TI32 0) (emit_handle H_stderr ([10] ++ io_argv0 (st_io st) ++ bytes_of_string ": Not writing to " ++ fname
                                   ++ bytes_of_string " (openout_any = " ++ choice ++ bytes_of_string "; no extended check)." ++ [10]) st)
               end
             | None => EStk (StType "kpseoutnameok argument") st
             end
    | _ => EStk (StType "kpseoutnameok arity") st
    end
  (* texmfmp.c texmf_yesno (var): kpse_var_value (var) is set and starts with t, y or 1 *)
  else if x =? X_texmfyesno then
    match args with
    | [a] => match xstring st a with
             | Some v => match lookup_bytes v (io_kpse (st_io st)) with
                         | Some (c :: _) => EOk (VI TI32 (if (c =? 116) || (c =? 121) || (c =? 49) then 1 else 0)) st
                         | _ => EOk (VI TI32 0) st
                         end
             | None => EStk (StType "texmfyesno argument") st
             end
    | _ => EStk (StType "texmfyesno arity") st
    end
  (* cpascal.h promptfilenamehelpmsg: the string literal "(Press Enter to retry, or
     Control-D to exit" (not WIN32); a C string literal is one static array: the model
     allocates it once and returns the same pointer every time *)
  else if x =? X_promptfilenamehelpmsg then
    let b := cstate st CS_promptmsg in
    if negb (b =? 0) then EOk (VP b 0) st else
    match alloc_cells (map KInt (bytes_of_string "(Press Enter to retry, or Control-D to exit" ++ [0])) st with
    | Some (st1, b1) => EOk (VP b1 0) (set_cstate st1 CS_promptmsg b1)
    | None => EStk (StOther "heap blocks exhausted") st
    end
  (* cpascal.h printcstring(STR) (print_bytes above) *)
  else if x =? X_printcstring then
    match args with
    | [a] => match xstring st a with
             | Some bs => print_bytes callp bs st
             | None => EStk (StType "printcstring argument") st
             end
    | _ => EStk (StType "printcstring arity") st
    end
  (* texmfmp.c getfilesize (s): find_input_file (s). Not found: nothing. Found: recorder off;
     stat: st_size, the length of the file's bytes in the snapshot (a file this run wrote, or
     one whose bytes the snapshot does not hold: Stuck), printed "%lu" and appended to the
     pool (pool_append) *)
  else if x =? X_getfilesize then
    match args with
    | [a] => match xint st a with
             | Some s =>
               match find_input_file st s with
               | Err e => EStk e st
               | Ok (st1, None) => ok st1
               | Ok (st1, Some fname) =>
                 match fs_stat (kenv_of st1) true fname with
                 | KOk (SFile (Some c) false) => pool_append st1 (dec_digits 30 (Z.of_nat (List.length c)) [])
                 | KOk (SFile _ _) => EStk (StExternal "getfilesize: st_size of a file this run wrote or whose bytes the snapshot does not hold") st1
                 | KOk _ => ok st1
                 | KStk m => EStk (StExternal m) st1
                 end
               end
             | None => EStk (StType "getfilesize argument") st
             end
    | _ => EStk (StType "getfilesize arity") st
    end
  (* utils.c removepdffile: if !kpathsea_debug (no -kpathsea-debug: 0) && outputfilename (a
     string number, 0 until the PDF file is opened) && !fixedpdfdraftmode: close the PDF file
     and remove it (not modelled: Stuck); otherwise nothing *)
  else if x =? X_removepdffile then
    match gint st G_outputfilename, gint st G_fixedpdfdraftmode with
    | Some o, Some d => if (o =? 0) || negb (d =? 0) then ok st
                        else EStk (StExternal "removepdffile: closing and removing the PDF file (not modelled)") st
    | _, _ => EStk (StType "removepdffile globals") st
    end
  (* synctex.c synctexabort: SYNCTEX_FILE is NULL (the model never opens one); root_name
     freed; SYNCTEX_IS_OFF = yes *)
  else if x =? X_synctexabort then ok (set_cstate st CS_synctex_off 1)
  (* pdftex.h: #define pdfassert assert. The pinned build does not define NDEBUG (the
     binary calls __assert_fail), so the condition is evaluated once (here: as the argument)
     and a false one prints glibc's message and abort()s (SIGABRT): Stuck *)
  else if x =? X_pdfassert then
    match args with
    | [a] => match xint st a with
             | Some 0 => EStk (StExternal "pdfassert: a failed assertion (__assert_fail, abort: not modelled)") st
             | Some _ => ok st
             | None => EStk (StType "pdfassert argument") st
             end
    | _ => EStk (StType "pdfassert arity") st
    end
  (* C strcmp(a, b): 0 when the two strings are equal; when they differ glibc returns a
     non-zero value whose magnitude is the library's: not modelled (Stuck) *)
  else if x =? X_strcmp then
    match args with
    | [a; b] => match xstring st a, xstring st b with
                | Some sa, Some sb => if list_eq_dec_bool sa sb then EOk (VI TI32 0) st
                                      else EStk (StExternal "strcmp of different strings (its value is glibc's)") st
                | _, _ => EStk (StType "strcmp arguments") st end
    | _ => EStk (StType "strcmp arity") st
    end
  (* ---- before the first page (the definitions above `ext`) ---- *)
  (* the output file (hyperref opens it at \begin{document}); what is written to it later goes
     through writepdf, writezip and writedvi, which are Stuck *)
  else if x =? X_bopenout then
    match args with [a] => open_output "bopenout" st a | _ => EStk (StType "bopenout arity") st end
  else if x =? X_getlpcode then font_code st G_pdffontlpbase 0 args
  else if x =? X_getrpcode then font_code st G_pdffontrpbase 0 args
  else if x =? X_getefcode then font_code st G_pdffontefbase 1000 args
  else if x =? X_getknbscode then font_code st G_pdffontknbsbase 0 args
  else if x =? X_getstbscode then font_code st G_pdffontstbsbase 0 args
  else if x =? X_getshbscode then font_code st G_pdffontshbsbase 0 args
  else if x =? X_getknbccode then font_code st G_pdffontknbcbase 0 args
  else if x =? X_getknaccode then font_code st G_pdffontknacbase 0 args
  else if x =? X_extxnoverd then
    match args with
    | [a; b; c] => match xint st a, xint st b, xint st c with
                   | Some x0, Some n, Some d => match ext_xn_over_d x0 n d with Ok z => EOk (VI TI32 z) st | Err e => EStk e st end
                   | _, _, _ => EStk (StType "extxnoverd arguments") st
                   end
    | _ => EStk (StType "extxnoverd arity") st
    end
  else if x =? X_round then
    match args with
    | [a] => match xfloat st a with
             | Some r => match zround r with Ok z => EOk (VI TI32 z) st | Err e => EStk e st end
             | None => EStk (StType "round argument") st
             end
    | _ => EStk (StType "round arity") st
    end
  (* cpascal.h fabs(x) ((x) >= 0.0 ? (x) : -(x)); its one call passes a variable *)
  else if x =? X_fabs then
    match args with
    | [a] => match xfloat st a with
             | Some r => EOk (VF (if PrimFloat.leb 0%float r then r else PrimFloat.opp r)) st
             | None => EStk (StType "fabs argument") st
             end
    | _ => EStk (StType "fabs arity") st
    end
  (* utils.c colorstackused: init_colorstacks (); return colstacks_used *)
  else if x =? X_colorstackused then
    let st1 := init_colorstacks st in EOk (VI TI32 (cstate st1 CS_colstacks_used)) st1
  (* utils.c newcolorstack (s, literal_mode, page_start): init_colorstacks (); -1 if there are
     MAX_COLORSTACKS; else the next number (makecstring (s), at most 1 MB, is kept in C only) *)
  else if x =? X_newcolorstack then
    match args with
    | [a; _; _] =>
      match xint st a with
      | Some s =>
        let st1 := init_colorstacks st in
        let n := cstate st1 CS_colstacks_used in
        if n =? MAX_COLORSTACKS then EOk (VI TI32 (-1)) st1 else
        match tex_string st1 s with
        | Some bs => if 1048576 <? Z.of_nat (List.length bs) + 1 then EStk (StExternal "makecstring: pdftex_fail on a string over 1 MB") st
                     else EOk (VI TI32 n) (set_cstate st1 CS_colstacks_used (n + 1))
        | None => EStk (StType "newcolorstack: string") st
        end
      | None => EStk (StType "newcolorstack argument") st
      end
    | _ => EStk (StType "newcolorstack arity") st
    end
  else if x =? X_escapestring then pool_rewrite st args (fun ps bs pp => esc_loop 4 enc_string ps bs pp [] false)
  else if x =? X_escapename then pool_rewrite st args (fun ps bs pp => esc_loop 3 enc_name ps bs pp [] false)
  else if x =? X_escapehex then pool_rewrite st args (fun ps bs pp => esc_loop 2 enc_hex ps bs pp [] false)
  else if x =? X_unescapehex then pool_rewrite st args (fun ps bs pp => unhex_loop ps bs pp [] None)
  (* texmfmp.c getmd5sum (s, file): file: find_input_file (s); not found, or fopen fails:
     nothing; else the MD5 of the file's bytes (the same limits as getfilesize); not file: of
     the string's bytes *)
  else if x =? X_getmd5sum then
    match args with
    | [a; b] =>
      match xint st a, xint st b with
      | Some s, Some file =>
        if file =? 0 then
          match tex_string st s with Some bs => put_md5 st bs | None => EStk (StType "getmd5sum: string") st end
        else
          match find_input_file st s with
          | Err e => EStk e st
          | Ok (st1, None) => ok st1
          | Ok (st1, Some fname) =>
            match fs_stat (kenv_of st1) true fname with
            | KOk (SFile (Some c) false) => put_md5 st1 c
            | KOk (SFile _ _) => EStk (StExternal "getmd5sum: a file this run wrote or whose bytes the snapshot does not hold") st1
            | KOk _ => ok st1
            | KStk m => EStk (StExternal m) st1
            end
          end
      | _, _ => EStk (StType "getmd5sum arguments") st
      end
    | _ => EStk (StType "getmd5sum arity") st
    end
  (* utils.c matchstrings (s, t, subcount, icase): poolptr + 10 >= poolsize: poolptr = poolsize;
     else regcomp (s, REG_EXTENDED), regexec (t): '1' or '0' appended. The answer is CLib's
     (`matches`), for the patterns re_parse accepts, printable ASCII text, no icase; where the
     match lies is kept in C for getmatch, which is Stuck. subcount only sizes that record *)
  else if x =? X_matchstrings then
    match args with
    | [a; b; c; d] =>
      match xint st a, xint st b, xint st c, xint st d, gint st G_poolptr, gint st G_poolsize with
      | Some s, Some t, Some sub, Some icase, Some pp, Some ps =>
        if ps <=? pp + 10 then match gput st G_poolptr (KInt ps) with Some st1 => ok st1 | None => EStk (StBounds "poolptr") st end else
        if negb (icase =? 0) || (1000 <? sub) then EStk (StExternal "matchstrings: icase, or a subcount over 1000 (not modelled)") st else
        match tex_string st s, tex_string st t with
        | Some pat, Some txt =>
          (* regexec's recursion on a pattern nested 16,384 deep overflows an 8 MB stack *)
          if (1000 <? Z.of_nat (List.length pat)) || (100000 <? Z.of_nat (List.length txt))
             || negb (forallb (fun ch => (32 <=? ch) && (ch <=? 126)) txt)
          then EStk (StExternal "matchstrings: a long string or a byte that is not printable ASCII (not modelled)") st else
          match re_parse pat with
          | None => EStk (StExternal "matchstrings: a pattern outside the modelled class") st
          | Some r => pool_append st [if matches r txt then 49 else 48]
          end
        | _, _ => EStk (StType "matchstrings: strings") st
        end
      | _, _, _, _, _, _ => EStk (StType "matchstrings arguments") st
      end
    | _ => EStk (StType "matchstrings arity") st
    end
  (* avlstuff.c avlputobj (objptr, t): avl_probe (PdfObjTree[t], {objtab[objptr].int0, objptr}) *)
  else if x =? X_avlputobj then
    match args with
    | [a; b] =>
      match xint st a, xint st b, gptr st G_objtab with
      | Some obj, Some t, Some (ob, oo) =>
        if (t <? 0) || (10 <? t) then EStk (StBounds "avlputobj: PdfObjTree") st else
        match nget st ob (oo + 5 * obj) with                  (* objentry: 5 cells, int0 first *)
        | None => EStk (StBounds "avlputobj: objtab") st
        | Some key =>
          let root := cstate st (CS_objtree + t) in
          match avl_probe 40 root key obj st with
          | None => EStk (StType "avlputobj: a string that is not there, or no block left") st
          | Some (st1, root', _) => ok (if root' =? root then st1 else set_cstate st1 (CS_objtree + t) root')
          end
        end
      | _, _, _ => EStk (StType "avlputobj arguments") st
      end
    | _ => EStk (StType "avlputobj arity") st
    end
  (* avlstuff.c avlfindobj (t, i, byname): the key is -i if byname > 0, else i; 0 if there is no
     tree or no such entry *)
  else if x =? X_avlfindobj then
    match args with
    | [a; b; c] =>
      match xint st a, xint st b, xint st c with
      | Some t, Some i, Some byname =>
        if (t <? 0) || (10 <? t) then EStk (StBounds "avlfindobj: PdfObjTree") st else
        if i =? -2147483648 then EStk StOverflow st else                        (* -i in C *)
        match avl_find 40 (cstate st (CS_objtree + t)) (if 0 <? byname then - i else i) st with
        | Some o => EOk (VI TI32 o) st
        | None => EStk (StType "avlfindobj: a string that is not there") st
        end
      | _, _, _ => EStk (StType "avlfindobj arguments") st
      end
    | _ => EStk (StType "avlfindobj arity") st
    end
  else if x =? X_deftounicode then
    match args with
    | [a; b] =>
      match xint st a, xint st b with
      | Some g, Some u =>
        match tex_string st g, tex_string st u with
        | Some glyph, Some unistr =>
          (* both are copied into 256-byte buffers; a NUL would end the C strings early *)
          if (255 <? Z.of_nat (List.length glyph)) || (255 <? Z.of_nat (List.length unistr))
             || existsb (Z.eqb 0) glyph || existsb (Z.eqb 0) unistr
          then EStk (StExternal "deftounicode: a string over 255 bytes or with a NUL (not modelled)") st
          else if tounicode_ok glyph unistr then ok (if cstate st CS_tounicode_defs =? 0 then set_cstate st CS_tounicode_defs 1 else st)
          else EStk (StExternal "deftounicode: pdftex_warn on a bad name or value (not modelled)") st
        | _, _ => EStk (StType "deftounicode: strings") st
        end
      | _, _ => EStk (StType "deftounicode arguments") st
      end
    | _ => EStk (StType "deftounicode arity") st
    end
  else stuck_ext x st.

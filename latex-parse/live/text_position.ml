(* Where a byte offset falls in a text. See the interface for what each function
   promises. *)

type t = {
  text : string;
  starts_newline : int array;
      (* The offset of the first byte of each line, when a line ends at "\n"
         only. The first entry is 0, so the array is never empty. *)
  starts_editor : int array;
      (* The same, when a line also ends at a "\r" that no "\n" follows. *)
  valid_utf8 : bool;
}

type line_end = Newline_only | Editor
type column_unit = Bytes | Code_points | Utf16_units
type position = { line : int; column : int }

let of_string (text : string) : t =
  let n = String.length text in
  let newline = ref [ 0 ] in
  let editor = ref [ 0 ] in
  let valid = ref true in
  let i = ref 0 in
  while !i < n do
    let d = String.get_utf_8_uchar text !i in
    if not (Uchar.utf_decode_is_valid d) then valid := false;
    (match String.unsafe_get text !i with
    | '\n' ->
        newline := (!i + 1) :: !newline;
        editor := (!i + 1) :: !editor
    | '\r' ->
        (* Before "\n" the pair ends the line, and the "\n" records it. *)
        if not (!i + 1 < n && String.unsafe_get text (!i + 1) = '\n') then
          editor := (!i + 1) :: !editor
    | _ -> ());
    i := !i + Uchar.utf_decode_length d
  done;
  {
    text;
    starts_newline = Array.of_list (List.rev !newline);
    starts_editor = Array.of_list (List.rev !editor);
    valid_utf8 = !valid;
  }

let length (t : t) : int = String.length t.text
let is_valid_utf8 (t : t) : bool = t.valid_utf8
let in_text (t : t) (off : int) : bool = 0 <= off && off <= length t

(* The index of the line that holds [off]: the last line whose first byte is at
   or before [off]. [starts.(0)] is 0 and [off] is 0 or more, so one exists. *)
let line_index (starts : int array) (off : int) : int =
  let lo = ref 0 and hi = ref (Array.length starts) in
  while !hi - !lo > 1 do
    let mid = (!lo + !hi) / 2 in
    if starts.(mid) <= off then lo := mid else hi := mid
  done;
  !lo

(* Reads the characters from [from] up to [off], where [from] is the first byte
   of a line. Returns the offset of the first byte of the character that holds
   [off] (it is [off] itself when [off] is not inside a character), and the
   number of code points and of UTF-16 units before that byte.

   Starting at a line start is safe: the byte before it is "\n" or "\r", and no
   character of several bytes contains one of those, so a character always
   begins there. *)
let scan (s : string) ~(from : int) ~(off : int) : int * int * int =
  let i = ref from and points = ref 0 and units = ref 0 in
  let go = ref true in
  while !go && !i < off do
    let d = String.get_utf_8_uchar s !i in
    let next = !i + Uchar.utf_decode_length d in
    if next > off then go := false
    else (
      incr points;
      (* A code point above U+FFFF takes two UTF-16 units. *)
      units :=
        !units
        + if Uchar.to_int (Uchar.utf_decode_uchar d) > 0xFFFF then 2 else 1;
      i := next)
  done;
  (!i, !points, !units)

let position (t : t) (line_end : line_end) (unit_ : column_unit) (off : int) :
    position option =
  if not (in_text t off) then None
  else
    let starts =
      match line_end with
      | Newline_only -> t.starts_newline
      | Editor -> t.starts_editor
    in
    let line = line_index starts off in
    let from = starts.(line) in
    let first_byte, points, units = scan t.text ~from ~off in
    let column =
      match unit_ with
      | Bytes -> first_byte - from
      | Code_points -> points
      | Utf16_units -> units
    in
    Some { line; column }

let range (t : t) (line_end : line_end) (unit_ : column_unit)
    ((start, stop) : int * int) : (position * position) option =
  if stop < start then None
  else
    match (position t line_end unit_ start, position t line_end unit_ stop) with
    | Some a, Some b -> Some (a, b)
    | _ -> None

let on_char_boundary (t : t) (off : int) : bool =
  in_text t off
  &&
  let from = t.starts_newline.(line_index t.starts_newline off) in
  let first_byte, _, _ = scan t.text ~from ~off in
  first_byte = off

let line_column_from_1 (t : t) (off : int) : (int * int) option =
  if not (in_text t off) then None
  else
    let line = line_index t.starts_newline off in
    Some (line + 1, off - t.starts_newline.(line) + 1)

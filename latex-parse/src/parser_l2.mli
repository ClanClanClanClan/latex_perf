(** Comprehensive LaTeX parser with located AST (spec §4, W40-52). *)

type loc = { line : int; col : int; offset : int; end_offset : int }
(** [loc]: location of a node. [offset] is the byte index of the first
    character; [end_offset] is the byte index just past the last character
    (equals [offset] for zero-length markers and for [Error] nodes). Used by the
    CST builder to compute spans without rescanning. *)

type cmd = { name : string; opts : string list; args : string list }

type node =
  | Word of string
  | Cmd of cmd
  | Group of node list
  | Environment of { env_name : string; opts : string list; body : node list }
  | MathInline of string
  | MathDisplay of string
  | Comment of string
  | Verbatim of { env_name : string; content : string }
  | Whitespace of string
  | Newline
  | Error of { message : string; position : int }

type located_node = { node : node; loc : loc }

type doc_section = {
  level : int;
  title : string;
  label : string option;
  children : doc_element list;
}

and doc_element =
  | Section of doc_section
  | Paragraph of located_node list
  | Float of {
      kind : string;
      label : string option;
      caption : string option;
      body : located_node list;
    }
  | MathBlock of { env_name : string; content : string }
  | RawNodes of located_node list

type document = {
  preamble : located_node list;
  body : doc_element list;
  labels : (string * loc) list;
  refs : (string * loc) list;
  errors : (string * loc) list;
  packages : (string * string option * loc) list;
  documentclass : (string * string option) option;
}

type dirty_region = { dr_start : int; dr_end : int }

(** {2 Readiness mode (2026-11-27 belt work, design prt REVISED)}

    The --compile-check readiness parse ([Validators.readiness_parse_errors]).
    (A') a line comment is skipped inside the raw math scans ($..$, \(..\),
    \[..\], math environments, tikzpicture) and a comment ends at CR; the $$
    scan stays raw. (B) an \iffalse..\fi span TeX certainly executes is skipped
    (C0 primitive \iffalse outside every vcu range; C1 known environment frames
    only; C2 no pending argument can reach it; C2' no optional argument open in
    its paragraph; C3 TeX's skip-mode scan finds its \fi exactly; C4 the span is
    brace-balanced). G1: where a raw brace/optional argument or \verb ends
    elsewhere than in TeX, or the parse stands inside a vcu range, readiness
    semantics switch off for the rest of the parse. G2: a lexical Extra
    \fi/\else/\or after a certified span re-parses without (B). *)

type dead_cfg = {
  fi_alias : string list;
  redefined : string list;
  counted_ifs : string list;
  window_off : bool;
  tilde_active : bool;
  utf8_active : bool;
  shorthand_active : bool;
  opt_scope_bof : bool;
  extra_envs : string list;
  removed_envs : string list;
}

type readiness = {
  comments : (int * int) array;
      (** sorted line-comment ranges (half-open, a to e) of the source *)
  vcu : (int * int) array;
      (** the full verbatim/comment/url range set of the source *)
  dead : dead_cfg option;  (** [None]: part (B) is off *)
}

val readiness_p_if : string list
(** P_IF: the primitive conditionals the skip-mode scan counts. *)

val readiness_fi_like : string list
(** Package \fi aliases the skip-mode scan aborts on. *)

val readiness_else_or : string list
val readiness_w_macro : string list
val readiness_env_ok : string list

val readiness_arity : (int * string list) list
(** Table A of the window: mandatory-argument counts. *)

type readiness_stats = {
  rs_certified : int;
  rs_fi_clamped : bool;
  rs_desync : bool;
  rs_reparsed : bool;
}

val readiness_stats : readiness -> string -> readiness_stats
(** Mechanism counters of the readiness parse (for tests). *)

val parse : string -> node list

val parse_located :
  ?readiness:readiness -> string -> located_node list * (string * loc) list
(** Without [?readiness]: the historical parse, byte for byte. With it: the
    readiness parse described above. *)

val parse_with_envs : string -> node list
val extract_document : string -> document
val parse_success : string -> bool
val find_dirty_region : string -> string -> dirty_region
val normalize_ws : string -> string
val normalize_punct : string -> string
val serialize : node list -> string

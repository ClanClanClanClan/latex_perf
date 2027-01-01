(* The first error of the checker's reader. See the interface.

   The list is built exactly as the compile check builds it: the reader's errors
   in the order they were recorded, then the removal of the one harmless kind
   (an end of the document inside an open group). *)

let first (src : string) : (string * Latex_parse_lib.Parser_l2.loc) option =
  let _nodes, errs = Latex_parse_lib.Parser_l2.parse_located src in
  match
    Latex_parse_lib.Validators.exonerate_benign_end_in_group ~source:src errs
  with
  | [] -> None
  | e :: _ -> Some e

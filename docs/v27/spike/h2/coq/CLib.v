(* Two C library computations of the boundary, as pure functions on bytes (no state):

   1. MD5, from the pinned source: texk/web2c/libmd5/md5.c (r78081), md5_init, md5_append,
      md5_finish and md5_process. The table of steps below is the 64 SET lines of md5_process
      in their order, (k, s, Ti), with the constants its #defines give.

   2. The yes/no answer of regcomp (REG_EXTENDED) + regexec, for a small class of patterns.
      pdfTeX calls the C library here, so there is no pinned source to follow: the claim is
      that glibc finds a match exactly when POSIX says there is one. Only the answer is
      modelled; where the match lies (\pdflastmatch) is not. The class: optional ^ first and
      optional $ last; literals (letters, digits, blank and the punctuation in `plain`);
      bracket lists of those (and .) with ranges inside digits, inside A-Z or inside a-z;
      groups, alternation, and at most one of * + ? after an atom. `re_parse` returns None on
      everything else (back-references, intervals, classes, the dot, escapes, inner anchors,
      an anchor beside a top-level alternation, empty branches), and the boundary is then
      Stuck. For this class what `matches` decides is the language `lang` below:
      matches_correct, proved. *)

From Coq Require Import ZArith List Bool.
Import ListNotations.
Local Open Scope Z_scope.

(* ---------------------------------------------------------------- MD5 *)
Definition m32 : Z := 4294967295.
Definition w32 (x : Z) : Z := Z.land x m32.
Definition not32 (x : Z) : Z := Z.lxor x m32.
(* #define ROTATE_LEFT(x, n) (((x) << (n)) | ((x) >> (32 - (n)))) *)
Definition rotl32 (x n : Z) : Z := Z.lor (w32 (Z.shiftl x n)) (Z.shiftr x (32 - n)).

Definition md5_ops1 : list (Z * Z * Z) :=
  [(0, 7, 3614090360); (1, 12, 3905402710); (2, 17, 606105819); (3, 22, 3250441966);
   (4, 7, 4118548399); (5, 12, 1200080426); (6, 17, 2821735955); (7, 22, 4249261313);
   (8, 7, 1770035416); (9, 12, 2336552879); (10, 17, 4294925233); (11, 22, 2304563134);
   (12, 7, 1804603682); (13, 12, 4254626195); (14, 17, 2792965006); (15, 22, 1236535329)].
Definition md5_ops2 : list (Z * Z * Z) :=
  [(1, 5, 4129170786); (6, 9, 3225465664); (11, 14, 643717713); (0, 20, 3921069994);
   (5, 5, 3593408605); (10, 9, 38016083); (15, 14, 3634488961); (4, 20, 3889429448);
   (9, 5, 568446438); (14, 9, 3275163606); (3, 14, 4107603335); (8, 20, 1163531501);
   (13, 5, 2850285829); (2, 9, 4243563512); (7, 14, 1735328473); (12, 20, 2368359562)].
Definition md5_ops3 : list (Z * Z * Z) :=
  [(5, 4, 4294588738); (8, 11, 2272392833); (11, 16, 1839030562); (14, 23, 4259657740);
   (1, 4, 2763975236); (4, 11, 1272893353); (7, 16, 4139469664); (10, 23, 3200236656);
   (13, 4, 681279174); (0, 11, 3936430074); (3, 16, 3572445317); (6, 23, 76029189);
   (9, 4, 3654602809); (12, 11, 3873151461); (15, 16, 530742520); (2, 23, 3299628645)].
Definition md5_ops4 : list (Z * Z * Z) :=
  [(0, 6, 4096336452); (7, 10, 1126891415); (14, 15, 2878612391); (5, 21, 4237533241);
   (12, 6, 1700485571); (3, 10, 2399980690); (10, 15, 4293915773); (1, 21, 2240044497);
   (8, 6, 1873313359); (15, 10, 4264355552); (6, 15, 2734768916); (13, 21, 1309151649);
   (4, 6, 4149444226); (11, 10, 3174756917); (2, 15, 718787259); (9, 21, 3951481745)].

(* #define F, G, H, I of rounds 1-4 *)
Definition md5_F (x y z : Z) : Z := Z.lor (Z.land x y) (Z.land (not32 x) z).
Definition md5_G (x y z : Z) : Z := Z.lor (Z.land x z) (Z.land y (not32 z)).
Definition md5_H (x y z : Z) : Z := Z.lxor (Z.lxor x y) z.
Definition md5_I (x y z : Z) : Z := Z.lxor y (Z.lor x (not32 z)).

(* SET(a, b, c, d, k, s, Ti): t = a + f(b,c,d) + X[k] + Ti; a = ROTATE_LEFT(t, s) + b.
   The next line's roles are (d, a, b, c). *)
Fixpoint md5_round (f : Z -> Z -> Z -> Z) (X : list Z) (ops : list (Z * Z * Z)) (r : Z * Z * Z * Z) : Z * Z * Z * Z :=
  match ops with
  | [] => r
  | (k, s, t) :: ops' =>
    let '(a, b, c, d) := r in
    let a' := w32 (rotl32 (w32 (a + f b c d + nth (Z.to_nat k) X 0 + t)) s + b) in
    md5_round f X ops' (d, a', b, c)
  end.

Definition md5_process (X : list Z) (r : Z * Z * Z * Z) : Z * Z * Z * Z :=
  let '(a, b, c, d) := r in
  let r1 := md5_round md5_F X md5_ops1 r in
  let r2 := md5_round md5_G X md5_ops2 r1 in
  let r3 := md5_round md5_H X md5_ops3 r2 in
  let '(a', b', c', d') := md5_round md5_I X md5_ops4 r3 in
  (w32 (a + a'), w32 (b + b'), w32 (c + c'), w32 (d + d')).

(* the data words are little-endian on both architectures (md5_process copies the bytes or
   reads them in place) *)
Fixpoint md5_words (n : nat) (bs : list Z) (acc : list Z) : list Z * list Z :=
  match n with
  | O => (rev_append acc [], bs)
  | S n' => match bs with
            | b0 :: b1 :: b2 :: b3 :: r =>
              md5_words n' r ((b0 + Z.shiftl b1 8 + Z.shiftl b2 16 + Z.shiftl b3 24) :: acc)
            | _ => (rev_append acc [], bs)
            end
  end.

Fixpoint md5_blocks (n : nat) (bs : list Z) (r : Z * Z * Z * Z) : Z * Z * Z * Z :=
  match n with
  | O => r
  | S n' => let '(X, rest) := md5_words 16 bs [] in md5_blocks n' rest (md5_process X r)
  end.

Fixpoint le_bytes (n : nat) (z : Z) : list Z :=
  match n with O => [] | S n' => Z.land z 255 :: le_bytes n' (Z.shiftr z 8) end.

(* md5_finish: 0x80, then zeros to 56 bytes mod 64 (((55 - bytes) & 63) + 1 bytes in all),
   then the length in bits, 64 bits, little-endian *)
Definition md5 (bs : list Z) : list Z :=
  let len := Z.of_nat (List.length bs) in
  let pad := 128 :: repeat 0 (Z.to_nat (Z.land (55 - len) 63)) in
  let all := rev_append (rev_append bs []) (pad ++ le_bytes 8 (len * 8)) in
  let '(a, b, c, d) := md5_blocks (Z.to_nat (Z.shiftr (Z.of_nat (List.length all)) 6)) all
                         (1732584193, 4023233417, 2562383102, 271733878) in
  le_bytes 4 a ++ le_bytes 4 b ++ le_bytes 4 c ++ le_bytes 4 d.

(* "%02X" of a byte *)
Definition hexdigit (v : Z) : Z := if v <? 10 then 48 + v else 55 + v.
Definition hex2 (v : Z) : list Z := [hexdigit (Z.shiftr v 4); hexdigit (Z.land v 15)].

(* ---------------------------------------------------------------- patterns *)
Inductive re : Type :=
| RNone | REps
| RSet (rs : list (Z * Z))       (* a byte in one of the ranges *)
| RAny                           (* any byte: only for a missing ^ or $ *)
| RSeq (a b : re) | RAlt (a b : re) | RStar (a : re).

Definition in_set (c : Z) (rs : list (Z * Z)) : bool :=
  existsb (fun r => (fst r <=? c) && (c <=? snd r)) rs.

Inductive lang : re -> list Z -> Prop :=
| LEps : lang REps []
| LSet c rs : in_set c rs = true -> lang (RSet rs) [c]
| LAny c : lang RAny [c]
| LSeq a b u v : lang a u -> lang b v -> lang (RSeq a b) (u ++ v)
| LAltL a b u : lang a u -> lang (RAlt a b) u
| LAltR a b u : lang b u -> lang (RAlt a b) u
| LStar0 a : lang (RStar a) []
| LStarS a u v : lang a u -> lang (RStar a) v -> lang (RStar a) (u ++ v).

Fixpoint nullable (r : re) : bool :=
  match r with
  | RNone | RSet _ | RAny => false | REps | RStar _ => true
  | RSeq a b => nullable a && nullable b | RAlt a b => nullable a || nullable b
  end.

Definition mkseq (b a : re) : re := match a with REps => b | _ => RSeq a b end.

(* partial derivatives: what may follow the byte c. There are at most as many different ones
   as the pattern has atoms, so a run is a walk through a small automaton *)
Fixpoint pd (c : Z) (r : re) : list re :=
  match r with
  | RNone | REps => []
  | RSet rs => if in_set c rs then [REps] else []
  | RAny => [REps]
  | RAlt a b => pd c a ++ pd c b
  | RSeq a b => map (mkseq b) (pd c a) ++ (if nullable a then pd c b else [])
  | RStar a => map (mkseq (RStar a)) (pd c a)
  end.

Fixpoint ranges_eqb (x y : list (Z * Z)) : bool :=
  match x, y with
  | [], [] => true
  | (a, b) :: x', (c, d) :: y' => (a =? c) && (b =? d) && ranges_eqb x' y'
  | _, _ => false
  end.
Fixpoint re_eqb (x y : re) : bool :=
  match x, y with
  | RNone, RNone | REps, REps | RAny, RAny => true
  | RSet a, RSet b => ranges_eqb a b
  | RSeq a b, RSeq c d | RAlt a b, RAlt c d => re_eqb a c && re_eqb b d
  | RStar a, RStar b => re_eqb a b
  | _, _ => false
  end.
Fixpoint add_new (xs acc : list re) : list re :=
  match xs with [] => acc | x :: r => add_new r (if existsb (re_eqb x) acc then acc else x :: acc) end.

Fixpoint run_re (s : list Z) (rs : list re) : bool :=
  match s with
  | [] => existsb nullable rs
  | c :: s' => run_re s' (fold_left (fun acc r => add_new (pd c r) acc) rs [])
  end.
Definition matches (r : re) (s : list Z) : bool := run_re s [r].

(* correctness *)
Lemma seq_inv a b s : lang (RSeq a b) s -> exists u v, s = u ++ v /\ lang a u /\ lang b v.
Proof. intro H; inversion H; subst; eauto. Qed.
Lemma alt_inv a b s : lang (RAlt a b) s -> lang a s \/ lang b s.
Proof. intro H; inversion H; subst; auto. Qed.

Lemma nullable_ok r : nullable r = true <-> lang r [].
Proof.
  induction r; cbn; split; intro H; try discriminate; try (inversion H; fail); try apply LEps; try apply LStar0; try reflexivity.
  - apply andb_true_iff in H as [H1 H2]. change (@nil Z) with (@nil Z ++ []). constructor; [apply IHr1 | apply IHr2]; assumption.
  - apply seq_inv in H as (u & v & E & Hu & Hv). symmetry in E. apply app_eq_nil in E as [-> ->]. apply andb_true_iff. split; [apply IHr1 | apply IHr2]; assumption.
  - apply orb_true_iff in H as [H | H]; [apply LAltL, IHr1 | apply LAltR, IHr2]; assumption.
  - apply orb_true_iff. apply alt_inv in H as [H | H]; [left; apply IHr1 | right; apply IHr2]; assumption.
Qed.

Lemma mkseq_ok a b s : lang (mkseq b a) s <-> lang (RSeq a b) s.
Proof.
  destruct a; cbn; try tauto. split; intro H.
  - change s with ([] ++ s). constructor; [constructor | assumption].
  - apply seq_inv in H as (u & v & -> & Hu & Hv). inversion Hu; subst. assumption.
Qed.

Lemma star_cons a c s : lang (RStar a) (c :: s) -> exists u v, s = u ++ v /\ lang a (c :: u) /\ lang (RStar a) v.
Proof.
  intro H. remember (RStar a) as r eqn:Er. remember (c :: s) as t eqn:Et. revert s Et.
  induction H; intros s Et; try discriminate. injection Er as ->.
  destruct u as [| x u]; cbn in Et.
  - apply IHlang2; [reflexivity | assumption].
  - injection Et as -> <-. exists u, v. auto.
Qed.

Lemma pd_ok c r s : (exists q, In q (pd c r) /\ lang q s) <-> lang r (c :: s).
Proof.
  revert s; induction r as [| | rs | | a IHa b IHb | a IHa b IHb | a IHa]; intro s; cbn [pd].
  - split; [intros (q & [] & _) | intro H; inversion H].
  - split; [intros (q & [] & _) | intro H; inversion H].
  - destruct (in_set c rs) eqn:E; split.
    + intros (q & [<- | []] & H). inversion H; subst. constructor; assumption.
    + intro H; inversion H; subst. exists REps; split; [left; reflexivity | constructor].
    + intros (q & [] & _).
    + intro H; inversion H; subst. congruence.
  - split.
    + intros (q & [<- | []] & H). inversion H; subst. constructor.
    + intro H; inversion H; subst. exists REps; split; [left; reflexivity | constructor].
  - split.
    + intros (q & Hq & H). apply in_app_or in Hq as [Hq | Hq].
      * apply in_map_iff in Hq as (p & <- & Hp). apply mkseq_ok, seq_inv in H as (u & v & -> & Hu & Hv).
        change (c :: u ++ v) with ((c :: u) ++ v). constructor; [apply IHa; eauto | assumption].
      * destruct (nullable a) eqn:E; [| destruct Hq]. change (c :: s) with ([] ++ (c :: s)).
        constructor; [apply nullable_ok; assumption | apply IHb; eauto].
    + intro H. apply seq_inv in H as (u & v & E2 & Hu & Hv). symmetry in E2. destruct u as [| x u]; cbn in E2.
      * subst v. apply IHb in Hv as (q & Hq & Hl). exists q; split; [| assumption].
        apply in_or_app; right. apply nullable_ok in Hu. rewrite Hu. assumption.
      * injection E2 as -> <-. apply IHa in Hu as (q & Hq & Hl). exists (mkseq b q); split.
        -- apply in_or_app; left. apply in_map; assumption.
        -- apply mkseq_ok. constructor; assumption.
  - split.
    + intros (q & Hq & H). apply in_app_or in Hq as [Hq | Hq]; [apply LAltL, IHa | apply LAltR, IHb]; eauto.
    + intro H. apply alt_inv in H as [H | H].
      * apply IHa in H as (q & Hq & Hl). exists q; split; [apply in_or_app; auto | assumption].
      * apply IHb in H as (q & Hq & Hl). exists q; split; [apply in_or_app; auto | assumption].
  - split.
    + intros (q & Hq & H). apply in_map_iff in Hq as (p & <- & Hp). apply mkseq_ok, seq_inv in H as (u & v & -> & Hu & Hv).
      change (c :: u ++ v) with ((c :: u) ++ v). constructor; [apply IHa; eauto | assumption].
    + intro H. apply star_cons in H as (u & v & -> & Hu & Hv). apply IHa in Hu as (q & Hq & Hl).
      exists (mkseq (RStar a) q); split; [apply in_map; assumption | apply mkseq_ok; constructor; assumption].
Qed.

Lemma ranges_eqb_ok x : forall y, ranges_eqb x y = true -> x = y.
Proof.
  induction x as [| [a b] x IH]; intros [| [c d] y] H; cbn in H; try discriminate; [reflexivity |].
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Z.eqb_eq in H1, H2. subst. f_equal. apply IH; assumption.
Qed.
Lemma re_eqb_ok x : forall y, re_eqb x y = true -> x = y.
Proof.
  induction x; intros y H; destruct y; cbn in H; try discriminate; try reflexivity.
  - f_equal. apply ranges_eqb_ok; assumption.
  - apply andb_true_iff in H as [H1 H2]. f_equal; [apply IHx1 | apply IHx2]; assumption.
  - apply andb_true_iff in H as [H1 H2]. f_equal; [apply IHx1 | apply IHx2]; assumption.
  - f_equal. apply IHx; assumption.
Qed.
Lemma add_new_ok xs : forall acc q, In q (add_new xs acc) <-> In q xs \/ In q acc.
Proof.
  induction xs as [| x xs IH]; intros acc q; cbn; [tauto |].
  rewrite IH. destruct (existsb (re_eqb x) acc) eqn:E; cbn; [| tauto].
  apply existsb_exists in E as (y & Hy & Exy). apply re_eqb_ok in Exy. subst y.
  split; [tauto |]. intros [[-> | H] | H]; auto.
Qed.
Lemma step_ok c rs : forall acc q,
  In q (fold_left (fun acc r => add_new (pd c r) acc) rs acc) <-> (exists r, In r rs /\ In q (pd c r)) \/ In q acc.
Proof.
  induction rs as [| r rs IH]; intros acc q; cbn.
  - split; [tauto | intros [(r & [] & _) | H]; assumption].
  - rewrite IH, add_new_ok. split.
    + intros [(r' & H1 & H2) | [H | H]]; [left; exists r'; auto | left; exists r; auto | auto].
    + intros [(r' & [<- | H1] & H2) | H]; [auto | left; exists r'; auto | auto].
Qed.
Lemma run_re_ok s : forall rs, run_re s rs = true <-> exists r, In r rs /\ lang r s.
Proof.
  induction s as [| c s IH]; intro rs; cbn.
  - rewrite existsb_exists. split; intros (r & H1 & H2); exists r; (split; [assumption | apply nullable_ok; assumption]).
  - rewrite IH. split.
    + intros (q & Hq & Hl). apply step_ok in Hq as [(r & Hr & Hq) | []]. exists r; split; [assumption |]. apply pd_ok; eauto.
    + intros (r & Hr & Hl). apply pd_ok in Hl as (q & Hq & Hl). exists q; split; [apply step_ok; left; eauto | assumption].
Qed.
Theorem matches_correct r s : matches r s = true <-> lang r s.
Proof.
  unfold matches. rewrite run_re_ok. split; [intros (q & [<- | []] & H); assumption | intro H; exists r; cbn; auto].
Qed.

(* ---- reading a pattern of the class *)
Definition is_digit (c : Z) : bool := (48 <=? c) && (c <=? 57).
Definition is_upper (c : Z) : bool := (65 <=? c) && (c <=? 90).
Definition is_lower (c : Z) : bool := (97 <=? c) && (c <=? 122).
(* letters, digits, the blank and 18 punctuation characters that POSIX leaves ordinary outside
   brackets (ASCII codes below: no parenthesis, bracket, brace, backslash, dot, bar, * + ? ^ $) *)
Definition plain (c : Z) : bool :=
  is_digit c || is_upper c || is_lower c
  || existsb (Z.eqb c) [32; 33; 34; 35; 37; 38; 39; 44; 45; 47; 58; 59; 60; 61; 62; 64; 95; 96; 126].
(* inside brackets: the same without the hyphen, plus the dot *)
Definition plain_br (c : Z) : bool := (c =? 46) || (plain c && negb (c =? 45)).
Definition same_kind (a b : Z) : bool :=
  (is_digit a && is_digit b) || (is_upper a && is_upper b) || (is_lower a && is_lower b).

(* after "[": the ranges and the rest after "]" *)
Fixpoint p_bracket (n : nat) (s : list Z) (acc : list (Z * Z)) : option (list (Z * Z) * list Z) :=
  match n with
  | O => None
  | S n' =>
    match s with
    | 93 :: r => match acc with [] => None | _ => Some (rev acc, r) end
    | a :: 45 :: b :: r => if same_kind a b && (a <=? b) then p_bracket n' r ((a, b) :: acc) else None
    | a :: r => if plain_br a then p_bracket n' r ((a, a) :: acc) else None
    | [] => None
    end
  end.

(* does a repetition sign come next? *)
Definition quantified (r : list Z) : bool := match r with (42 | 43 | 63) :: _ => true | _ => false end.

(* one optional repetition sign after an atom; a second one is outside the class. So is a star or
   a plus on something that can match the empty string: glibc's regexec, asked where the groups
   match, does not always return then (example in unit/README.md) *)
Definition p_post (a : re) (s : list Z) : option (re * list Z) :=
  match s with
  | 42 :: r => if quantified r || nullable a then None else Some (RStar a, r)
  | 43 :: r => if quantified r || nullable a then None else Some (RSeq a (RStar a), r)
  | 63 :: r => if quantified r then None else Some (RAlt REps a, r)
  | _ => Some (a, s)
  end.

Fixpoint p_alt (n : nat) (s : list Z) : option (re * list Z) :=
  match n with
  | O => None
  | S n' => match p_seq n' s with
            | Some (a, 124 :: r) => match p_alt n' r with Some (b, r') => Some (RAlt a b, r') | None => None end
            | x => x
            end
  end
with p_seq (n : nat) (s : list Z) : option (re * list Z) :=      (* one atom or more *)
  match n with
  | O => None
  | S n' =>
    let atom := match s with
                | 40 :: r => match p_alt n' r with Some (a, 41 :: r') => Some (a, r') | _ => None end
                | 91 :: r => match p_bracket n' r [] with Some (rs, r') => Some (RSet rs, r') | None => None end
                | c :: r => if plain c then Some (RSet [(c, c)], r) else None
                | [] => None
                end in
    match atom with
    | Some (a, r) =>
      match p_post a r with
      | Some (a', ([] | 41 :: _ | 124 :: _) as r') => Some (a', r')
      | Some (a', r') => match p_seq n' r' with Some (b, r'') => Some (RSeq a' b, r'') | None => None end
      | None => None
      end
    | None => None
    end
  end.

Definition re_parse (s : list Z) : option re :=
  let '(hd, s1) := match s with 94 :: r => (true, r) | _ => (false, s) end in
  let '(tl, s2) := match rev' s1 with 36 :: r => (true, rev' r) | _ => (false, s1) end in
  let n := (2 * List.length s2 + 2)%nat in
  (* beside an anchor only one branch (^ and $ bind closer than |) *)
  match (if hd || tl then p_seq n s2 else p_alt n s2) with
  | Some (r, []) => let r1 := if hd then r else RSeq (RStar RAny) r in Some (if tl then r1 else RSeq r1 (RStar RAny))
  | _ => None
  end.

(* ---------------------------------------------------------------- examples, checked when this file compiles *)
From Coq Require Import String Ascii.
Local Definition B (s : string) : list Z := map (fun c => Z.of_nat (nat_of_ascii c)) (list_ascii_of_string s).
Local Definition hx (s : string) : list Z := flat_map hex2 (md5 (B s)).
(* the test suite of RFC 1321, appendix A.5 *)
Example md5_1 : hx "" = B "D41D8CD98F00B204E9800998ECF8427E". Proof. vm_compute. reflexivity. Qed.
Example md5_2 : hx "a" = B "0CC175B9C0F1B6A831C399E269772661". Proof. vm_compute. reflexivity. Qed.
Example md5_3 : hx "abc" = B "900150983CD24FB0D6963F7D28E17F72". Proof. vm_compute. reflexivity. Qed.
Example md5_4 : hx "message digest" = B "F96B697D7CB7938D525A2F31AAF161D0". Proof. vm_compute. reflexivity. Qed.
Example md5_5 : hx "abcdefghijklmnopqrstuvwxyz" = B "C3FCD3D76192E4007DFB496CCA67E13B". Proof. vm_compute. reflexivity. Qed.
Example md5_6 : hx "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789" = B "D174AB98D277D9F5A5611C2C9F419D9F".
Proof. vm_compute. reflexivity. Qed.
Example md5_7 : hx "12345678901234567890123456789012345678901234567890123456789012345678901234567890"
                = B "57EDF4A22BE3C955AC49DA2E2107B67A". Proof. vm_compute. reflexivity. Qed.

Local Definition ans (p s : string) : option bool := match re_parse (B p) with Some r => Some (matches r (B s)) | None => None end.
Local Definition mt_size : string := "^([0-9]+([.,][0-9]+)?|[.,][0-9]+)(em|ex|cm|mm|in|pc|pt|dd|cc|bp|sp|nd|nc|px)? *$".
Example re_1 : map (ans mt_size) ["10"; "10.5pt"; ",5 "; "10.pt"; ""; "pt"; "10pt x"]%string
               = map Some [true; true; true; false; false; false; false]. Proof. vm_compute. reflexivity. Qed.
Example re_2 : map (fun p => ans p "xaby") ["ab"; "^ab"; "ab$"; "b|z"; "z|w"; "^xa?b+y$"]%string
               = map Some [true; false; false; true; false; true]. Proof. vm_compute. reflexivity. Qed.
Example re_3 : map (fun p => ans p "a") ["^a|b"; "a**"; "()"; "a||b"; "."; "a{2}"; "\(a"; "[^a]"; "[a-Z]"; "a^b"; "*a"; "(a"; "[]a]"]%string
               = repeat None 13. Proof. vm_compute. reflexivity. Qed.

(** Language.v \u2014 Stage 1 of 5: Sequential Language with Named Commutative Blocks

    We define:
      - A flat state model (global/local split deferred to Stage 3).
      - A WHILE-like language extended with Named Commutative Blocks (NCBs).
      - Small-step semantics ↝ and multi-step ↝* matching the paper's redex rules.
      - Working examples that will become running examples throughout the formalization.

    NCBs have the form  f⟨v\u2080,\u2026,v\u2099⟩{ body }.
    At runtime they reduce to their body in one step; the label and parameters
    are inspected only by the concurrent scheduler and commutativity verifier. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Logic.FunctionalExtensionality.
Import ListNotations.

Open Scope string_scope.

(* ================================================================= *)
(** * 1. Identifiers and State *)
(* ================================================================= *)

Definition var       := string.
Definition ncb_label := string.

(** A [state] maps variable names to natural numbers.
    Stage 3 will split this into a global component (shared across jobs)
    and a local component (private to a single job). *)
Definition state := var -> nat.

Definition empty_state : state := fun _ => 0.

(** [update s x n]: state s with variable x mapped to n. *)
Definition update (s : state) (x : var) (n : nat) : state :=
  fun y => if String.eqb y x then n else s y.

(** Notation:  (x !-> n ; s)  means  update s x n.
    This reads "x maps to n, rest as in s", matching test.v's style. *)
Notation "x '!->' n ';' s" :=
  (update s x n) (at level 100, n at next level, right associativity).

(** Example state for Ex. 2.1:  arr0 = 5, all other vars = 0. *)
Definition ex21_state : state := ("arr0" !-> 5 ; empty_state).

(* ================================================================= *)
(** * 2. Arithmetic and Boolean Expressions *)
(* ================================================================= *)

Inductive aexp : Type :=
  | ANum   : nat -> aexp
  | AVar   : var -> aexp
  | APlus  : aexp -> aexp -> aexp
  | AMinus : aexp -> aexp -> aexp
  | AMult  : aexp -> aexp -> aexp.

Fixpoint aeval (s : state) (a : aexp) : nat :=
  match a with
  | ANum n       => n
  | AVar x       => s x
  | APlus  a1 a2 => aeval s a1 + aeval s a2
  | AMinus a1 a2 => aeval s a1 - aeval s a2
  | AMult  a1 a2 => aeval s a1 * aeval s a2
  end.

Inductive bexp : Type :=
  | BTrue  : bexp
  | BFalse : bexp
  | BEq    : aexp -> aexp -> bexp
  | BLe    : aexp -> aexp -> bexp
  | BNot   : bexp -> bexp
  | BAnd   : bexp -> bexp -> bexp.

Fixpoint beval (s : state) (b : bexp) : bool :=
  match b with
  | BTrue       => true
  | BFalse      => false
  | BEq  a1 a2  => Nat.eqb (aeval s a1) (aeval s a2)
  | BLe  a1 a2  => Nat.leb (aeval s a1) (aeval s a2)
  | BNot b1     => negb (beval s b1)
  | BAnd b1 b2  => andb (beval s b1) (beval s b2)
  end.

(* ================================================================= *)
(** * 3. Commands with Named Commutative Blocks *)
(* ================================================================= *)

(** Commands of the NCB language.  [CNCB] adds Named Commutative Blocks
    to ordinary WHILE. *)
Inductive cmd : Type :=
  | CSkip  : cmd
  | CAsgn  : var -> aexp -> cmd
  | CSeq   : cmd -> cmd -> cmd
  | CIf    : bexp -> cmd -> cmd -> cmd
  | CWhile : bexp -> cmd -> cmd
  (** [CNCB lbl params body]:
        lbl    \u2014 the NCB label (e.g. "f")
        params \u2014 the input variable names visible to the scheduler
        body   \u2014 the statement inside the block *)
  | CNCB   : ncb_label -> list var -> cmd -> cmd.

Notation "'SKIP'"  := CSkip.
Notation "x '::=' a" :=
  (CAsgn x a) (at level 60).
Notation "c1 ';;' c2" :=
  (CSeq c1 c2) (at level 80, right associativity).
Notation "'IF' b 'THEN' c1 'ELSE' c2 'END'" :=
  (CIf b c1 c2) (at level 80).
Notation "'WHILE' b 'DO' c 'END'" :=
  (CWhile b c) (at level 80).
(** NCB "f" DO body END  mirrors  f⟨\u2026⟩{ body }.
    Parameters (the ⟨\u2026⟩ part) are not exposed in the notation here;
    they are tracked as a separate [list var] field in Stage 3's job model. *)
Notation "'NCB' lbl 'DO' c 'END'" :=
  (CNCB lbl [] c) (at level 0, lbl at level 1, c at level 80).

(* ================================================================= *)
(** * 4. Running Example: Ex. 2.1 task bodies *)
(* ================================================================= *)

(** From Ex. 2.1 of the paper:
      Task 2 (label f):  arr[i] := arr[i] + calc(i)\u00b2
      Task 3 (label g):  arr[i] := arr[i] + compute(i)

    We flatten array indexing as "arr0" (index i = 0) and inline the
    functions as constants:
      calc(0) = 2  \u2192  calc(0)\u00b2 = 4
      compute(0) = \u22121 encoded as (arr0 - 1)  *)

(** Task 2 body for i = 0:  arr0 := arr0 + 4
    We record the NCB params explicitly via [CNCB]. *)
Definition task2_body : cmd :=
  CNCB "f" ["i_param"; "arr_param"]
    ("arr0" ::= APlus (AVar "arr0") (ANum 4)).

(** Task 3 body for i = 0:  arr0 := arr0 - 1  *)
Definition task3_body : cmd :=
  CNCB "g" ["i_param"; "arr_param"]
    ("arr0" ::= AMinus (AVar "arr0") (ANum 1)).

(** Serial order f then g *)
Definition seq_f_then_g : cmd := task2_body ;; task3_body.

(** Serial order g then f *)
Definition seq_g_then_f : cmd := task3_body ;; task2_body.

(* ================================================================= *)
(** * 5. Small-step Semantics *)
(* ================================================================= *)

(** ⟨c, \u03c3⟩ ↝ ⟨c', \u03c3'⟩  matches the redex reductions in Fig. apx-redex.
    The key rule is [S_NCB]: an NCB block reduces to its body in one step,
    erasing the label and parameters. *)

Reserved Notation "⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩"
  (at level 40, c at next level, s at next level,
               c' at next level, s' at next level).

Inductive step : cmd -> state -> cmd -> state -> Prop :=

  | S_Asgn : forall x a s,
      ⟨ x ::= a , s ⟩ ↝ ⟨ SKIP , (x !-> aeval s a ; s) ⟩

  | S_Seq1 : forall c1 c1' c2 s s',
      ⟨ c1 , s ⟩ ↝ ⟨ c1' , s' ⟩ ->
      ⟨ c1 ;; c2 , s ⟩ ↝ ⟨ c1' ;; c2 , s' ⟩

  | S_SeqSkip : forall c2 s,
      ⟨ SKIP ;; c2 , s ⟩ ↝ ⟨ c2 , s ⟩

  | S_IfTrue : forall b c1 c2 s,
      beval s b = true ->
      ⟨ IF b THEN c1 ELSE c2 END , s ⟩ ↝ ⟨ c1 , s ⟩

  | S_IfFalse : forall b c1 c2 s,
      beval s b = false ->
      ⟨ IF b THEN c1 ELSE c2 END , s ⟩ ↝ ⟨ c2 , s ⟩

  | S_While : forall b c s,
      ⟨ WHILE b DO c END , s ⟩ ↝
      ⟨ IF b THEN (c ;; WHILE b DO c END) ELSE SKIP END , s ⟩

  (** The key NCB rule: label and params are erased; body takes over. *)
  | S_NCB : forall lbl ps body s,
      ⟨ CNCB lbl ps body , s ⟩ ↝ ⟨ body , s ⟩

where "⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩" := (step c s c' s').

(** Multi-step: reflexive-transitive closure of ↝. *)
Reserved Notation "⟨ c , s ⟩ ↝* ⟨ c' , s' ⟩"
  (at level 40, c at next level, s at next level,
               c' at next level, s' at next level).

Inductive multi_step : cmd -> state -> cmd -> state -> Prop :=
  | MS_Refl : forall c s,
      ⟨ c , s ⟩ ↝* ⟨ c , s ⟩
  | MS_Step : forall c1 s1 c2 s2 c3 s3,
      ⟨ c1 , s1 ⟩ ↝  ⟨ c2 , s2 ⟩ ->
      ⟨ c2 , s2 ⟩ ↝* ⟨ c3 , s3 ⟩ ->
      ⟨ c1 , s1 ⟩ ↝* ⟨ c3 , s3 ⟩

where "⟨ c , s ⟩ ↝* ⟨ c' , s' ⟩" := (multi_step c s c' s').

Lemma multi_step_trans : forall c1 s1 c2 s2 c3 s3,
  ⟨ c1 , s1 ⟩ ↝* ⟨ c2 , s2 ⟩ ->
  ⟨ c2 , s2 ⟩ ↝* ⟨ c3 , s3 ⟩ ->
  ⟨ c1 , s1 ⟩ ↝* ⟨ c3 , s3 ⟩.
Proof.
  intros c1 s1 c2 s2 c3 s3 H.
  induction H as [| c1 s1 c2' s2' c3' s3' Hstep Hmulti IH]; intros Hrest.
  - exact Hrest.
  - eapply MS_Step. { exact Hstep. } apply IH. exact Hrest.
Qed.

Lemma multi_step_seq1 : forall c1 c1' c2 s s',
  ⟨ c1 , s ⟩ ↝* ⟨ c1' , s' ⟩ ->
  ⟨ c1 ;; c2 , s ⟩ ↝* ⟨ c1' ;; c2 , s' ⟩.
Proof.
  intros c1 c1' c2 s s' H.
  induction H as [| c1 s1 c2' s2 c3 s3 Hstep Hmulti IH].
  - apply MS_Refl.
  - eapply MS_Step. { apply S_Seq1. exact Hstep. } exact IH.
Qed.

(* ================================================================= *)
(** * 6. Examples *)
(* ================================================================= *)

(** Example 6.1: An NCB block unwraps to its body in exactly one step. *)
Example ncb_one_step :
  forall s,
  ⟨ NCB "f" DO "x" ::= ANum 42 END , s ⟩ ↝
  ⟨ "x" ::= ANum 42 , s ⟩.
Proof.
  intro s. apply S_NCB.
Qed.

(** Example 6.2: An NCB block fully reduces to SKIP in two steps. *)
Example ncb_reduces_to_skip :
  forall s,
  ⟨ NCB "f" DO "x" ::= ANum 42 END , s ⟩ ↝*
  ⟨ SKIP , ("x" !-> 42 ; s) ⟩.
Proof.
  intro s.
  eapply MS_Step. { apply S_NCB. }
  eapply MS_Step. { apply S_Asgn. }
  apply MS_Refl.
Qed.

(** Example 6.3 (Ex. 2.1, serial order f then g):
    arr0 = 5  \u2192[f]\u2192  arr0 = 9  \u2192[g]\u2192  arr0 = 8  *)
Example ex21_f_then_g :
  ⟨ seq_f_then_g , ex21_state ⟩ ↝*
  ⟨ SKIP , ("arr0" !-> 8 ; ("arr0" !-> 9 ; ex21_state)) ⟩.
Proof.
  unfold seq_f_then_g, task2_body, task3_body.
  eapply MS_Step. { apply S_Seq1. apply S_NCB. }
  eapply MS_Step. { apply S_Seq1. apply S_Asgn. }
  eapply MS_Step. { apply S_SeqSkip. }
  eapply MS_Step. { apply S_NCB. }
  eapply MS_Step. { apply S_Asgn. }
  apply MS_Refl.
Qed.

(** Example 6.4 (Ex. 2.1, serial order g then f):
    arr0 = 5  \u2192[g]\u2192  arr0 = 4  \u2192[f]\u2192  arr0 = 8  *)
Example ex21_g_then_f :
  ⟨ seq_g_then_f , ex21_state ⟩ ↝*
  ⟨ SKIP , ("arr0" !-> 8 ; ("arr0" !-> 4 ; ex21_state)) ⟩.
Proof.
  unfold seq_g_then_f, task3_body, task2_body.
  eapply MS_Step. { apply S_Seq1. apply S_NCB. }
  eapply MS_Step. { apply S_Seq1. apply S_Asgn. }
  eapply MS_Step. { apply S_SeqSkip. }
  eapply MS_Step. { apply S_NCB. }
  eapply MS_Step. { apply S_Asgn. }
  apply MS_Refl.
Qed.

(** Example 6.5: Both serial orders yield arr0 = 8 (verifying Ex. 2.1). *)
Lemma ex21_both_orders_agree :
  ("arr0" !-> 8 ; ("arr0" !-> 9 ; ex21_state)) "arr0" =
  ("arr0" !-> 8 ; ("arr0" !-> 4 ; ex21_state)) "arr0".
Proof.
  unfold update. simpl. reflexivity.
Qed.

(* ================================================================= *)
(** * 7. Written Variables *)
(* ================================================================= *)

(** [writes c]: the variables that [c] may assign (a syntactic
    over-approximation).  The well-formedness rules (W1) and (W2) of
    Sec. 4 are stated in terms of it (Commutativity.v, §9). *)
Fixpoint writes (c : cmd) : list var :=
  match c with
  | CSkip       => []
  | CAsgn x _   => [x]
  | CSeq c1 c2  => writes c1 ++ writes c2
  | CIf _ c1 c2 => writes c1 ++ writes c2
  | CWhile _ c1 => writes c1
  | CNCB _ _ c1 => writes c1
  end.

(** A step never introduces new written variables. *)
Lemma step_writes_incl : forall c s c' s',
  ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ -> incl (writes c') (writes c).
Proof.
  intros c s c' s' H.
  induction H; simpl; unfold incl in *; intros y Hy;
    repeat rewrite in_app_iff in *; simpl in *; firstorder.
Qed.

(** A step leaves every variable that the command does not write unchanged. *)
Lemma step_unwritten : forall c s c' s' x,
  ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ -> ~ In x (writes c) -> s' x = s x.
Proof.
  intros c s c' s' x H.
  induction H as [y a s | c1 c1' c2 s s' Hstep IH | | | | |];
    simpl; intros Hx; try reflexivity.
  - unfold update. destruct (String.eqb x y) eqn:E; [| reflexivity].
    apply String.eqb_eq in E. subst. exfalso. apply Hx. left. reflexivity.
  - apply IH. intro Hin. apply Hx. apply in_or_app. left. exact Hin.
Qed.

(** ... and so does any number of steps.  This is what makes the final
    fragment-local states of Def. Valid safe to discard under (W1)/(W2). *)
Lemma multi_step_unwritten : forall c s c' s' x,
  ⟨ c , s ⟩ ↝* ⟨ c' , s' ⟩ -> ~ In x (writes c) -> s' x = s x.
Proof.
  intros c s c' s' x H.
  induction H as [| c1 s1 c2 s2 c3 s3 Hstep Hmulti IH]; intros Hx.
  - reflexivity.
  - rewrite IH.
    + eapply step_unwritten; eassumption.
    + intro Hin. apply Hx. eapply step_writes_incl; eassumption.
Qed.

(* ================================================================= *)
(** * 8. What's next: Stage 2 (Commutativity.v) *)
(* ================================================================= *)

(** Commutativity.v defines NCB declarations (parameters, read-only inputs
    In_f, body locals), the merge σ_f ⊕ σ_gl in which the local state takes
    precedence, the well-formedness rules (W1)/(W2), a syntax for
    commutativity conditions interpreted over the state triple Π, and
    [sound_comm_cond] (Def. Valid). *)

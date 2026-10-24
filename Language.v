(** Language.v — Stage 1 of 5: Sequential Language with Named Commutative Blocks

    We define:
      - States over locations: scalar variables and array cells, with
        integer values (the paper's [int] and [int[]]).
      - A WHILE-like language extended with Named Commutative Blocks (NCBs),
        array reads/stores, pure function calls (e.g. [calc(i)]), and the
        [newJob] statement of job-generating programs (Sec. 5).
      - Small-step semantics ↝ and multi-step ↝* matching the paper's redex rules.
      - Determinism, sequencing inversion, and two evaluators used by the
        examples: [exec] for loop-free code and the fuel-bounded [run]. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Logic.FunctionalExtensionality.
Import ListNotations.

Open Scope string_scope.
Open Scope Z_scope.

(* ================================================================= *)
(** * 1. Identifiers, Locations, and State *)
(* ================================================================= *)

Notation var := string.
Definition ncb_label := string.

(** A location is a scalar variable or an array cell [a[i]].  Arrays are
    total maps from indices to values, so allocation is not modeled. *)
Inductive loc : Type :=
  | LVar  : var -> loc
  | LElem : var -> Z -> loc.

Coercion LVar : string >-> loc.

(** The variable name a location belongs to.  Scoping (Vars_gl, frames,
    W1/W2) is stated over names: an array is shared or local as a whole. *)
Definition base (l : loc) : var :=
  match l with LVar x => x | LElem a _ => a end.

Definition loc_eqb (l1 l2 : loc) : bool :=
  match l1, l2 with
  | LVar x, LVar y => String.eqb x y
  | LElem a i, LElem b j => String.eqb a b && Z.eqb i j
  | _, _ => false
  end.

Lemma loc_eqb_eq : forall l1 l2, loc_eqb l1 l2 = true <-> l1 = l2.
Proof.
  intros [x | a i] [y | b j]; simpl; split; intros H; try discriminate.
  - apply String.eqb_eq in H. subst. reflexivity.
  - injection H as ->. apply String.eqb_refl.
  - apply andb_true_iff in H as [Ha Hi].
    apply String.eqb_eq in Ha. apply Z.eqb_eq in Hi. subst. reflexivity.
  - injection H as -> ->. rewrite String.eqb_refl, Z.eqb_refl. reflexivity.
Qed.

Lemma loc_eqb_refl : forall l, loc_eqb l l = true.
Proof. intros l. apply loc_eqb_eq. reflexivity. Qed.

Lemma loc_eqb_neq : forall l1 l2, loc_eqb l1 l2 = false <-> l1 <> l2.
Proof.
  intros l1 l2. rewrite <- loc_eqb_eq. destruct (loc_eqb l1 l2); split;
    intros H; try reflexivity; try discriminate; exfalso; apply H; reflexivity.
Qed.

(** A [state] maps locations to integers. *)
Definition state := loc -> Z.

Definition empty_state : state := fun _ => 0.

(** [update s l n]: state s with location l mapped to n. *)
Definition update (s : state) (l : loc) (n : Z) : state :=
  fun l' => if loc_eqb l' l then n else s l'.

(** Notation:  (x !-> n ; s)  means  update s x n. *)
Notation "x '!->' n ';' s" :=
  (update s x n) (at level 100, n at next level, right associativity).

(** Example state for Ex. 2.1:  arr[0] = 5, everything else 0. *)
Definition ex21_state : state := (LElem "arr" 0 !-> 5 ; empty_state).

(* ================================================================= *)
(** * 2. Arithmetic and Boolean Expressions *)
(* ================================================================= *)

(** [AFun f e] is a call [f(e)] of a pure function such as [calc] in
    Ex. motivation.  It is a shallow embedding: [f] is any Rocq function,
    so a result proved for [AFun f] holds for every pure [f]. *)
Inductive aexp : Type :=
  | ANum   : Z -> aexp
  | AVar   : var -> aexp
  | AArr   : var -> aexp -> aexp
  | APlus  : aexp -> aexp -> aexp
  | AMinus : aexp -> aexp -> aexp
  | AMult  : aexp -> aexp -> aexp
  | ADiv   : aexp -> aexp -> aexp
  | AMod   : aexp -> aexp -> aexp
  | AFun   : (Z -> Z) -> aexp -> aexp.

Fixpoint aeval (s : state) (a : aexp) : Z :=
  match a with
  | ANum n       => n
  | AVar x       => s (LVar x)
  | AArr x e     => s (LElem x (aeval s e))
  | APlus  a1 a2 => aeval s a1 + aeval s a2
  | AMinus a1 a2 => aeval s a1 - aeval s a2
  | AMult  a1 a2 => aeval s a1 * aeval s a2
  | ADiv   a1 a2 => aeval s a1 / aeval s a2
  | AMod   a1 a2 => aeval s a1 mod aeval s a2
  | AFun f e     => f (aeval s e)
  end.

Inductive bexp : Type :=
  | BTrue  : bexp
  | BFalse : bexp
  | BEq    : aexp -> aexp -> bexp
  | BLe    : aexp -> aexp -> bexp
  | BLt    : aexp -> aexp -> bexp
  | BNot   : bexp -> bexp
  | BAnd   : bexp -> bexp -> bexp
  | BOr    : bexp -> bexp -> bexp.

Fixpoint beval (s : state) (b : bexp) : bool :=
  match b with
  | BTrue       => true
  | BFalse      => false
  | BEq  a1 a2  => Z.eqb (aeval s a1) (aeval s a2)
  | BLe  a1 a2  => Z.leb (aeval s a1) (aeval s a2)
  | BLt  a1 a2  => Z.ltb (aeval s a1) (aeval s a2)
  | BNot b1     => negb (beval s b1)
  | BAnd b1 b2  => andb (beval s b1) (beval s b2)
  | BOr  b1 b2  => orb (beval s b1) (beval s b2)
  end.

(* ================================================================= *)
(** * 3. Commands with Named Commutative Blocks *)
(* ================================================================= *)

(** Commands of the NCB language.  [CNCB] adds Named Commutative Blocks
    to ordinary WHILE.  A local declaration [int x = e;] is an assignment
    to a variable listed as local in the NCB's declaration (Commutativity.v). *)
Inductive cmd : Type :=
  | CSkip  : cmd
  | CAsgn  : var -> aexp -> cmd
  | CStore : var -> aexp -> aexp -> cmd           (* a[i] = e *)
  | CSeq   : cmd -> cmd -> cmd
  | CIf    : bexp -> cmd -> cmd -> cmd
  | CWhile : bexp -> cmd -> cmd
  (** [CNCB lbl params body]:
        lbl    — the NCB label (e.g. "f")
        params — the named parameters x̄
        body   — the statement inside the block *)
  | CNCB   : ncb_label -> list var -> cmd -> cmd
  (** [CNewJob tid args]: the job-generating program's
      newJob(tid, args) (Sec. 5).  It has no sequential reduction; the
      scheduler's ForkTask rule (Jobs.v) executes it, and inlining
      (JobGen.v) replaces it by the body of task [tid]. *)
  | CNewJob : nat -> list var -> cmd.

Coercion AVar : string >-> aexp.
Coercion ANum : Z >-> aexp.

Declare Scope ncb_scope.
Delimit Scope ncb_scope with ncb.
Bind Scope ncb_scope with aexp bexp cmd.

Notation "a '+' b"   := (APlus a b)  (at level 50, left associativity) : ncb_scope.
Notation "a '-' b"   := (AMinus a b) (at level 50, left associativity) : ncb_scope.
Notation "a '*' b"   := (AMult a b)  (at level 40, left associativity) : ncb_scope.
Notation "a '/' b"   := (ADiv a b)   (at level 40, left associativity) : ncb_scope.
Notation "a 'mod' b" := (AMod a b)   (at level 40, no associativity) : ncb_scope.
(** [a !! i] is the array read a[i]. *)
Notation "a '!!' i" := (AArr a i) (at level 1, i at level 0) : ncb_scope.
Notation "a '==' b"  := (BEq a b)        (at level 70, no associativity) : ncb_scope.
Notation "a '!=' b"  := (BNot (BEq a b)) (at level 70, no associativity) : ncb_scope.
Notation "a '<=' b"  := (BLe a b)        (at level 70, no associativity) : ncb_scope.
Notation "a '<' b"   := (BLt a b)        (at level 70, no associativity) : ncb_scope.
Notation "a '>' b"   := (BLt b a)        (at level 70, no associativity) : ncb_scope.
(** The paper's [&&], [||], [!] are written /\, \/, ~ (with their Prop
    precedences, so that [a == b \/ c < d] needs no parentheses). *)
Notation "a '/\' b"  := (BAnd a b) (at level 80, right associativity) : ncb_scope.
Notation "a '\/' b"  := (BOr a b)  (at level 85, right associativity) : ncb_scope.
Notation "'~' b"     := (BNot b)   (at level 75, right associativity) : ncb_scope.

Notation "'SKIP'"  := CSkip.
Notation "x '::=' a" :=
  (CAsgn x a) (at level 60).
(** [a <[ i ]> ::= e] is the array store a[i] = e. *)
Notation "a '<[' i ']>' '::=' e" :=
  (CStore a i e) (at level 60, i at level 200) : ncb_scope.
Notation "c1 ';;' c2" :=
  (CSeq c1 c2) (at level 80, right associativity).
Notation "'IF' b 'THEN' c1 'ELSE' c2 'END'" :=
  (CIf b c1 c2) (at level 80).
Notation "'WHILE' b 'DO' c 'END'" :=
  (CWhile b c) (at level 80).
(** NCB "f" DO body END  is  f⟨⟩{ body }.  Parameters are usually given
    through the [ncb] record of Commutativity.v. *)
Notation "'NCB' lbl 'DO' c 'END'" :=
  (CNCB lbl [] c) (at level 0, lbl at level 1, c at level 80).

(* ================================================================= *)
(** * 4. Running Example: Ex. 2.1 task bodies *)
(* ================================================================= *)

(** Task 2 (label f):  arr[0] = arr[0] + 4      (calc(0)² = 4)
    Task 3 (label g):  arr[0] = arr[0] - 1 *)
Definition task2_body : cmd :=
  CNCB "f" ["i"] ("arr" <[ 0 ]> ::= "arr" !! 0 + 4).

Definition task3_body : cmd :=
  CNCB "g" ["i"] ("arr" <[ 0 ]> ::= "arr" !! 0 - 1).

(** Serial order f then g *)
Definition seq_f_then_g : cmd := task2_body ;; task3_body.

(** Serial order g then f *)
Definition seq_g_then_f : cmd := task3_body ;; task2_body.

(* ================================================================= *)
(** * 5. Small-step Semantics *)
(* ================================================================= *)

(** ⟨c, σ⟩ ↝ ⟨c', σ'⟩  matches the redex reductions in Fig. apx-redex.
    The key rule is [S_NCB]: an NCB block reduces to its body in one step,
    erasing the label and parameters. *)

Reserved Notation "⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩"
  (at level 40, c at next level, s at next level,
               c' at next level, s' at next level).

Inductive step : cmd -> state -> cmd -> state -> Prop :=

  | S_Asgn : forall x a s,
      ⟨ x ::= a , s ⟩ ↝ ⟨ SKIP , (x !-> aeval s a ; s) ⟩

  | S_Store : forall a i e s,
      ⟨ CStore a i e , s ⟩ ↝ ⟨ SKIP , (LElem a (aeval s i) !-> aeval s e ; s) ⟩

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

(** A terminating run of [c1 ;; c2] runs [c1] to completion first. *)
Lemma seq_inv : forall c1 c2 s s',
  ⟨ c1 ;; c2 , s ⟩ ↝* ⟨ SKIP , s' ⟩ ->
  exists s1, ⟨ c1 , s ⟩ ↝* ⟨ SKIP , s1 ⟩ /\ ⟨ c2 , s1 ⟩ ↝* ⟨ SKIP , s' ⟩.
Proof.
  intros c1 c2 s s' H.
  remember (c1 ;; c2) as c eqn:Ec. remember SKIP as k eqn:Ek.
  revert c1 c2 Ec.
  induction H as [| ca sa cb sb cc sc Hstep Hmulti IH]; intros c1 c2 Ec; subst.
  - discriminate.
  - inversion Hstep; subst.
    + destruct (IH eq_refl c1' c2 eq_refl) as [s1 [H1 H2]].
      exists s1. split; [eapply MS_Step; eassumption | exact H2].
    + exists sb. split; [apply MS_Refl | exact Hmulti].
Qed.

(** SKIP has no outgoing steps. *)
Lemma skip_no_step : forall c' s s',
  ~ ⟨ SKIP , s ⟩ ↝ ⟨ c' , s' ⟩.
Proof.
  intros c' s s' H. inversion H.
Qed.

(** The semantics is deterministic. *)
Lemma step_det : forall c s c1 s1 c2 s2,
  ⟨ c , s ⟩ ↝ ⟨ c1 , s1 ⟩ -> ⟨ c , s ⟩ ↝ ⟨ c2 , s2 ⟩ -> c1 = c2 /\ s1 = s2.
Proof.
  intros c s c1 s1 c2 s2 H1. revert c2 s2.
  induction H1; intros c2' s2' H2; inversion H2; subst;
    try (split; reflexivity); try congruence.
  - destruct (IHstep _ _ H6) as [-> ->]. split; reflexivity.
  - inversion H1.
  - inversion H5.
Qed.

Lemma multi_skip_det : forall c s s1 s2,
  ⟨ c , s ⟩ ↝* ⟨ SKIP , s1 ⟩ -> ⟨ c , s ⟩ ↝* ⟨ SKIP , s2 ⟩ -> s1 = s2.
Proof.
  intros c s s1 s2 H1. remember SKIP as k eqn:Ek. revert s2.
  induction H1 as [c s | ca sa cb sb cc sc Hstep Hmulti IH]; intros s2 H2; subst.
  - inversion H2; subst; [reflexivity | exfalso; eapply skip_no_step; eassumption].
  - inversion H2; subst.
    + exfalso. eapply skip_no_step. exact Hstep.
    + destruct (step_det _ _ _ _ _ _ Hstep H) as [-> ->].
      apply IH; [reflexivity | assumption].
Qed.

(** A terminating run of a loop either exits at once or runs the body
    and then the loop again. *)
Lemma while_inv : forall b c s s',
  ⟨ WHILE b DO c END , s ⟩ ↝* ⟨ SKIP , s' ⟩ ->
  (beval s b = false /\ s' = s) \/
  (beval s b = true /\ exists s1, ⟨ c , s ⟩ ↝* ⟨ SKIP , s1 ⟩ /\
                                  ⟨ WHILE b DO c END , s1 ⟩ ↝* ⟨ SKIP , s' ⟩).
Proof.
  intros b c s s' H.
  inversion H as [| ? ? ? ? ? ? H1 H2]; subst. inversion H1; subst.
  inversion H2 as [| ? ? ? ? ? ? H3 H4]; subst. inversion H3; subst.
  - right. split; [assumption |]. apply seq_inv. exact H4.
  - left. split; [assumption |].
    inversion H4; subst; [reflexivity | exfalso; eapply skip_no_step; eassumption].
Qed.

(* ================================================================= *)
(** * 6. Evaluators *)
(* ================================================================= *)

(** Loop-free code (no WHILE, no newJob) has a direct denotation [exec]. *)
Fixpoint loop_free (c : cmd) : bool :=
  match c with
  | CWhile _ _ | CNewJob _ _ => false
  | CSeq c1 c2 | CIf _ c1 c2 => loop_free c1 && loop_free c2
  | CNCB _ _ c1 => loop_free c1
  | _ => true
  end.

Fixpoint exec (c : cmd) (s : state) : state :=
  match c with
  | CSkip => s
  | CAsgn x a => (x !-> aeval s a ; s)
  | CStore a i e => (LElem a (aeval s i) !-> aeval s e ; s)
  | CSeq c1 c2 => exec c2 (exec c1 s)
  | CIf b c1 c2 => if beval s b then exec c1 s else exec c2 s
  | CNCB _ _ c1 => exec c1 s
  | CWhile _ _ | CNewJob _ _ => s
  end.

Lemma exec_correct : forall c s,
  loop_free c = true -> ⟨ c , s ⟩ ↝* ⟨ SKIP , exec c s ⟩.
Proof.
  induction c; intros st Hlf; simpl in *; try discriminate.
  - apply MS_Refl.
  - eapply MS_Step; [apply S_Asgn | apply MS_Refl].
  - eapply MS_Step; [apply S_Store | apply MS_Refl].
  - apply andb_true_iff in Hlf as [H1 H2].
    eapply multi_step_trans; [apply multi_step_seq1; apply IHc1; exact H1 |].
    eapply MS_Step; [apply S_SeqSkip | apply IHc2; exact H2].
  - apply andb_true_iff in Hlf as [H1 H2].
    destruct (beval st b) eqn:Hb.
    + eapply MS_Step; [apply S_IfTrue; exact Hb | apply IHc1; exact H1].
    + eapply MS_Step; [apply S_IfFalse; exact Hb | apply IHc2; exact H2].
  - eapply MS_Step; [apply S_NCB | apply IHc; exact Hlf].
Qed.

(** Every terminating run of loop-free code ends in [exec c s]. *)
Lemma run_loop_free : forall c s s',
  loop_free c = true -> ⟨ c , s ⟩ ↝* ⟨ SKIP , s' ⟩ -> s' = exec c s.
Proof.
  intros c s s' Hlf H. eapply multi_skip_det; [exact H | apply exec_correct; exact Hlf].
Qed.

(** A fuel-bounded interpreter, for running code with loops on concrete states. *)
Fixpoint run (fuel : nat) (c : cmd) (s : state) : option state :=
  match fuel with
  | O => None
  | S n =>
      match c with
      | CSkip => Some s
      | CAsgn x a => Some (x !-> aeval s a ; s)
      | CStore a i e => Some (LElem a (aeval s i) !-> aeval s e ; s)
      | CSeq c1 c2 =>
          match run n c1 s with Some s1 => run n c2 s1 | None => None end
      | CIf b c1 c2 => if beval s b then run n c1 s else run n c2 s
      | CWhile b c1 =>
          if beval s b then
            match run n c1 s with Some s1 => run n (CWhile b c1) s1 | None => None end
          else Some s
      | CNCB _ _ c1 => run n c1 s
      | CNewJob _ _ => None
      end
  end.

Lemma run_sound : forall n c s s',
  run n c s = Some s' -> ⟨ c , s ⟩ ↝* ⟨ SKIP , s' ⟩.
Proof.
  induction n as [| n IH]; intros c s s' H; [discriminate |].
  destruct c; simpl in H.
  - injection H as <-. apply MS_Refl.
  - injection H as <-. eapply MS_Step; [apply S_Asgn | apply MS_Refl].
  - injection H as <-. eapply MS_Step; [apply S_Store | apply MS_Refl].
  - destruct (run n c1 s) as [s1 |] eqn:E1; [| discriminate].
    eapply multi_step_trans; [apply multi_step_seq1; apply IH; exact E1 |].
    eapply MS_Step; [apply S_SeqSkip | apply IH; exact H].
  - destruct (beval s b) eqn:Hb.
    + eapply MS_Step; [apply S_IfTrue; exact Hb | apply IH; exact H].
    + eapply MS_Step; [apply S_IfFalse; exact Hb | apply IH; exact H].
  - eapply MS_Step; [apply S_While |].
    destruct (beval s b) eqn:Hb.
    + destruct (run n c s) as [s1 |] eqn:E1; [| discriminate].
      eapply MS_Step; [apply S_IfTrue; exact Hb |].
      eapply multi_step_trans; [apply multi_step_seq1; apply IH; exact E1 |].
      eapply MS_Step; [apply S_SeqSkip | apply IH; exact H].
    + injection H as <-.
      eapply MS_Step; [apply S_IfFalse; exact Hb | apply MS_Refl].
  - eapply MS_Step; [apply S_NCB | apply IH; exact H].
  - discriminate.
Qed.

(* ================================================================= *)
(** * 7. Examples *)
(* ================================================================= *)

(** An NCB block unwraps to its body in exactly one step. *)
Example ncb_one_step :
  forall s,
  ⟨ NCB "f" DO "x" ::= 42 END , s ⟩ ↝
  ⟨ "x" ::= 42 , s ⟩.
Proof.
  intro s. apply S_NCB.
Qed.

(** Ex. 2.1, both serial orders:
    arr[0] = 5  →[f]→  9  →[g]→  8   and   5  →[g]→  4  →[f]→  8 *)
Example ex21_f_then_g :
  ⟨ seq_f_then_g , ex21_state ⟩ ↝* ⟨ SKIP , exec seq_f_then_g ex21_state ⟩.
Proof. apply exec_correct. reflexivity. Qed.

Example ex21_g_then_f :
  ⟨ seq_g_then_f , ex21_state ⟩ ↝* ⟨ SKIP , exec seq_g_then_f ex21_state ⟩.
Proof. apply exec_correct. reflexivity. Qed.

Lemma ex21_both_orders_agree :
  exec seq_f_then_g ex21_state (LElem "arr" 0) = 8 /\
  exec seq_g_then_f ex21_state (LElem "arr" 0) = 8.
Proof. split; reflexivity. Qed.

(* ================================================================= *)
(** * 8. Written Variables *)
(* ================================================================= *)

(** [writes c]: the variable names that [c] may assign (a syntactic
    over-approximation; a store [a[i] = e] writes the name [a]).  The
    well-formedness rules (W1) and (W2) of Sec. 4 are stated in terms of
    it (Commutativity.v, §9). *)
Fixpoint writes (c : cmd) : list var :=
  match c with
  | CSkip        => []
  | CAsgn x _    => [x]
  | CStore a _ _ => [a]
  | CSeq c1 c2   => writes c1 ++ writes c2
  | CIf _ c1 c2  => writes c1 ++ writes c2
  | CWhile _ c1  => writes c1
  | CNCB _ _ c1  => writes c1
  | CNewJob _ _  => []
  end.

(** A step never introduces new written variables. *)
Lemma step_writes_incl : forall c s c' s',
  ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ -> incl (writes c') (writes c).
Proof.
  intros c s c' s' H.
  induction H; simpl; unfold incl in *; intros y Hy;
    repeat rewrite in_app_iff in *; simpl in *; firstorder.
Qed.

(** A step leaves every location whose name the command does not write unchanged. *)
Lemma step_unwritten : forall c s c' s' l,
  ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ -> ~ In (base l) (writes c) -> s' l = s l.
Proof.
  intros c s c' s' l H.
  induction H as [y a s | a i e s | c1 c1' c2 s s' Hstep IH | | | | |];
    simpl; intros Hx; try reflexivity.
  - unfold update. destruct (loc_eqb l y) eqn:E; [| reflexivity].
    apply loc_eqb_eq in E. subst. exfalso. apply Hx. left. reflexivity.
  - unfold update. destruct (loc_eqb l (LElem a (aeval s i))) eqn:E; [| reflexivity].
    apply loc_eqb_eq in E. subst. exfalso. apply Hx. left. reflexivity.
  - apply IH. intro Hin. apply Hx. apply in_or_app. left. exact Hin.
Qed.

(** ... and so does any number of steps.  This is what makes the final
    fragment-local states of Def. Valid safe to discard under (W1)/(W2). *)
Lemma multi_step_unwritten : forall c s c' s' l,
  ⟨ c , s ⟩ ↝* ⟨ c' , s' ⟩ -> ~ In (base l) (writes c) -> s' l = s l.
Proof.
  intros c s c' s' l H.
  induction H as [| c1 s1 c2 s2 c3 s3 Hstep Hmulti IH]; intros Hx.
  - reflexivity.
  - rewrite IH.
    + eapply step_unwritten; eassumption.
    + intro Hin. apply Hx. eapply step_writes_incl; eassumption.
Qed.

(* ================================================================= *)
(** * 9. Stripping newJob *)
(* ================================================================= *)

(** [strip c] replaces each newJob by SKIP: the job's own sequential
    effect, once its children are spawned elsewhere (Jobs.v). *)
Fixpoint strip (c : cmd) : cmd :=
  match c with
  | CNewJob _ _ => SKIP
  | CSeq c1 c2 => strip c1 ;; strip c2
  | CIf b c1 c2 => CIf b (strip c1) (strip c2)
  | CWhile b c1 => CWhile b (strip c1)
  | CNCB l ps c1 => CNCB l ps (strip c1)
  | _ => c
  end.

Fixpoint no_newjob (c : cmd) : bool :=
  match c with
  | CNewJob _ _ => false
  | CSeq c1 c2 | CIf _ c1 c2 => no_newjob c1 && no_newjob c2
  | CWhile _ c1 | CNCB _ _ c1 => no_newjob c1
  | _ => true
  end.

Lemma strip_id : forall c, no_newjob c = true -> strip c = c.
Proof.
  induction c; simpl; intros H; try reflexivity; try discriminate;
    try (apply andb_true_iff in H as [H1 H2]; rewrite IHc1, IHc2 by assumption;
         reflexivity);
    rewrite IHc by assumption; reflexivity.
Qed.

Lemma strip_step : forall c s c' s',
  ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ -> ⟨ strip c , s ⟩ ↝ ⟨ strip c' , s' ⟩.
Proof.
  intros c s c' s' H. induction H; simpl.
  - apply S_Asgn.
  - apply S_Store.
  - apply S_Seq1. exact IHstep.
  - apply S_SeqSkip.
  - apply S_IfTrue. assumption.
  - apply S_IfFalse. assumption.
  - apply S_While.
  - apply S_NCB.
Qed.

Lemma strip_multi : forall c s c' s',
  ⟨ c , s ⟩ ↝* ⟨ c' , s' ⟩ -> ⟨ strip c , s ⟩ ↝* ⟨ strip c' , s' ⟩.
Proof.
  intros c s c' s' H. induction H; [apply MS_Refl |].
  eapply MS_Step; [apply strip_step; eassumption | assumption].
Qed.

(* ================================================================= *)
(** * 10. What's next: Stage 2 (Commutativity.v) *)
(* ================================================================= *)

(** Commutativity.v defines NCB declarations (parameters, read-only inputs
    In_f, body locals), the merge σ_f ⊕ σ_gl in which the local state takes
    precedence, the well-formedness rules (W1)/(W2), a syntax for
    commutativity conditions interpreted over the partitioned state Π, and
    [sound_comm_cond] (Def. Valid).  Examples.v checks the paper's examples;
    JobGen.v formalizes ReconstructAST and faithfulness. *)

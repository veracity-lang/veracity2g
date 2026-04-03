Require Import Coq.Strings.String.

(* A simple WHILE language with Hoare logic in Rocq *)

Require Import Coq.Strings.String.
Require Import Coq.Bool.Bool.
Require Import Coq.Arith.Arith.
Require Import Coq.Init.Nat.
Require Import Coq.Lists.List.

Open Scope string_scope.

(* ================================================================= *)
(** ** States and Expressions *)
(* ================================================================= *)

Definition var := string.

(** A state maps variable names to natural numbers. *)
Definition state := var -> nat.

Definition empty_state : state := fun _ => 0.

Definition update (s : state) (x : var) (n : nat) : state :=
  fun y => if String.eqb y x then n else s y.

Notation "s '!->' n ';' x" := (update s x n)
  (at level 100, n at next level, right associativity).

(** Arithmetic expressions *)
Inductive aexp : Type :=
  | ANum  : nat -> aexp
  | AVar  : var -> aexp
  | APlus : aexp -> aexp -> aexp
  | AMinus: aexp -> aexp -> aexp
  | AMult : aexp -> aexp -> aexp.

Fixpoint aeval (s : state) (a : aexp) : nat :=
  match a with
  | ANum  n     => n
  | AVar  x     => s x
  | APlus  a1 a2 => aeval s a1 + aeval s a2
  | AMinus a1 a2 => aeval s a1 - aeval s a2
  | AMult  a1 a2 => aeval s a1 * aeval s a2
  end.

(** Boolean expressions *)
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
  | BEq  a1 a2  => Nat.eqb  (aeval s a1) (aeval s a2)
  | BLe  a1 a2  => Nat.leb  (aeval s a1) (aeval s a2)
  | BNot b1     => negb (beval s b1)
  | BAnd b1 b2  => andb (beval s b1) (beval s b2)
  end.

(* ================================================================= *)
(** ** Commands (the WHILE language) *)
(* ================================================================= *)

Inductive cmd : Type :=
  | CSkip  : cmd
  | CAsgn  : var -> aexp -> cmd
  | CSeq   : cmd -> cmd -> cmd
  | CIf    : bexp -> cmd -> cmd -> cmd
  | CWhile : bexp -> cmd -> cmd.

Notation "'SKIP'" := CSkip.
Notation "x '::=' a" := (CAsgn x a) (at level 60).
Notation "c1 ;; c2" := (CSeq c1 c2) (at level 80, right associativity).
Notation "'IF' b 'THEN' c1 'ELSE' c2 'END'" :=
  (CIf b c1 c2) (at level 80, right associativity).
Notation "'WHILE' b 'DO' c 'END'" :=
  (CWhile b c) (at level 80, right associativity).

(* ================================================================= *)
(** ** Big-step operational semantics *)
(* ================================================================= *)

Reserved Notation "⟪ c , s ⟫ => s'" (at level 40).

Inductive bigstep : cmd -> state -> state -> Prop :=
  | BS_Skip : forall s,
      ⟪ SKIP , s ⟫ => s

  | BS_Asgn : forall s x a,
      ⟪ x ::= a , s ⟫ => (s !-> aeval s a ; x)

  | BS_SeqStep : forall c1 c2 s s' s'',
      ⟪ c1 , s  ⟫ => s'  ->
      ⟪ c2 , s' ⟫ => s'' ->
      ⟪ c1 ;; c2 , s ⟫ => s''

  | BS_IfTrue : forall b c1 c2 s s',
      beval s b = true ->
      ⟪ c1 , s ⟫ => s' ->
      ⟪ IF b THEN c1 ELSE c2 END , s ⟫ => s'

  | BS_IfFalse : forall b c1 c2 s s',
      beval s b = false ->
      ⟪ c2 , s ⟫ => s' ->
      ⟪ IF b THEN c1 ELSE c2 END , s ⟫ => s'

  | BS_WhileFalse : forall b c s,
      beval s b = false ->
      ⟪ WHILE b DO c END , s ⟫ => s

  | BS_WhileTrue : forall b c s s' s'',
      beval s b = true ->
      ⟪ c , s  ⟫ => s'  ->
      ⟪ WHILE b DO c END , s' ⟫ => s'' ->
      ⟪ WHILE b DO c END , s  ⟫ => s''

where "⟪ c , s ⟫ => s'" := (bigstep c s s').

(* ================================================================= *)
(** ** Hoare Logic *)
(* ================================================================= *)

(** Assertions are predicates on states. *)
Definition assertion := state -> Prop.

(** Assertion entailment *)
Definition assert_implies (P Q : assertion) : Prop :=
  forall s, P s -> Q s.

Notation "P ->> Q" := (assert_implies P Q)
  (at level 90).

(* Hoare triple: { P } c { Q } *)
Definition hoare_triple (P : assertion) (c : cmd) (Q : assertion) : Prop :=
  forall s s', P s -> ( ⟪ c , s ⟫ => s' ) -> Q s'.

Notation "{{ P }} c {{ Q }}" := (hoare_triple P c Q)
  (at level 90, c at next level).

(** Substitution: P[a/x] — the assertion P with x replaced by a *)
Definition asgn_sub (x : var) (a : aexp) (P : assertion) : assertion :=
  fun s => P (s !-> aeval s a ; x).

Notation "P [ x |-> a ]" := (asgn_sub x a P)
  (at level 10, x at next level).

(* ================================================================= *)
(** ** Hoare Logic Rules (as lemmas) *)
(* ================================================================= *)

(** Skip rule *)
Lemma hoare_skip : forall P,
  {{ P }} SKIP {{ P }}.
Proof.
  intros P s s' HP Hstep.
  inversion Hstep; subst.
  exact HP.
Qed.

(** Assignment rule *)
Lemma hoare_asgn : forall P x a,
  {{ P [ x |-> a ] }} x ::= a {{ P }}.
Proof.
  intros P x a s s' HP Hstep.
  inversion Hstep; subst.
  exact HP.
Qed.

(** Sequencing rule *)
Lemma hoare_seq : forall P Q R c1 c2,
  {{ P }} c1 {{ Q }} ->
  {{ Q }} c2 {{ R }} ->
  {{ P }} c1 ;; c2 {{ R }}.
Proof.
  intros P Q R c1 c2 H1 H2 s s'' HP Hstep.
  inversion Hstep; subst.
  apply H2 with s'.
  - apply H1 with s; assumption.
  - assumption.
Qed.

(** If rule *)
Lemma hoare_if : forall P Q b c1 c2,
  {{ fun s => P s /\ beval s b = true  }} c1 {{ Q }} ->
  {{ fun s => P s /\ beval s b = false }} c2 {{ Q }} ->
  {{ P }} IF b THEN c1 ELSE c2 END {{ Q }}.
Proof.
  intros P Q b c1 c2 Htrue Hfalse s s' HP Hstep.
  inversion Hstep; subst.
  - apply Htrue with s; auto.
  - apply Hfalse with s; auto.
Qed.

(** Consequence rule *)
Lemma hoare_consequence : forall P P' Q Q' c,
  P ->> P' ->
  {{ P' }} c {{ Q' }} ->
  Q' ->> Q ->
  {{ P }} c {{ Q }}.
Proof.
  intros P P' Q Q' c Hpre Htriple Hpost s s' HP Hstep.
  apply Hpost.
  apply Htriple with s.
  - apply Hpre; exact HP.
  - exact Hstep.
Qed.

Lemma hoare_consequence_pre : forall P P' Q c,
  P ->> P' ->
  {{ P' }} c {{ Q }} ->
  {{ P }} c {{ Q }}.
Proof.
  intros P P' Q c Hpre Htriple.
  apply hoare_consequence with P' Q; auto.
  intros s H; exact H.
Qed.

Lemma hoare_consequence_post : forall P Q Q' c,
  {{ P }} c {{ Q' }} ->
  Q' ->> Q ->
  {{ P }} c {{ Q }}.
Proof.
  intros P Q Q' c Htriple Hpost.
  apply hoare_consequence with P Q'; auto.
  intros s H; exact H.
Qed.

(** While rule — the loop rule *)
(**
   The invariant I must satisfy:
     - { I /\ b } body { I }        (invariant is preserved by the body)
   Then:
     { I } WHILE b DO body END { I /\ ~b }
*)
Lemma hoare_while : forall I b c,
  {{ fun s => I s /\ beval s b = true }} c {{ I }} ->
  {{ I }} WHILE b DO c END {{ fun s => I s /\ beval s b = false }}.
Proof.
  intros I b c Hbody.
  intros s s' HI Hstep.
  (* Induction on the derivation of the big-step relation *)
  remember (WHILE b DO c END) as loop eqn:Heq.
  induction Hstep; inversion Heq; subst.
  - (* WhileFalse *)
    split; assumption.
  - (* WhileTrue *)
    apply IHHstep2.
    + apply Hbody with s.
      * split; assumption.
      * assumption.
    + reflexivity. 
Qed.
(* ================================================================= *)
(** Commutativity definitions *)
(* ================================================================= *)
Definition commute_st (c1 c2 : cmd) (s0:state) : Prop :=
    forall s1 s12 s2 s21,
    ⟪ c1 , s0 ⟫ => s1 ->
    ⟪ c2 , s1 ⟫ => s12 ->
    ⟪ c2 , s0 ⟫ => s2 ->
    ⟪ c1 , s2 ⟫ => s21 ->
    s12 = s21.

Definition commute_cond (c1 c2 : cmd) (p:assertion) : Prop :=
   forall s, p s -> commute_st c1 c2 s.

Notation "p =~> c1 |><| c2" := (commute_cond c1 c2 p)
  (at level 50, c2 at next level).

Definition inv_test (P:assertion) (b:bexp) : assertion :=
   fun s => P s /\ beval s b = true.

Notation "P /-\ b" := (inv_test P b)
  (at level 10, b at next level).

Lemma commute_while : forall P b c1 c2,
  {{ P /-\ b }} c2 {{ P }} ->
  commute_cond c1 c2 (P /-\ b) ->
  {{ P /-\ b }} c2 {{ P /-\ b }} ->
  {{ P /-\ b }} c2 {{ P /-\ b }} ->
  (* Conclusion *)
  P =~> (WHILE b DO c2 END) |><| c1.
Proof.
  intros P b c1 c2 H1 H2 H3 H4.
  (* Induction on the derivation of the big-step relation *)
  remember (WHILE b DO c2 END) as loop eqn:Heq.
  induction Hstep; inversion Heq; subst.
  - (* WhileFalse *)
    split; assumption.
  - (* WhileTrue *)
    apply IHHstep2.
    + apply Hbody with s.
      * split; assumption.
      * assumption.
    + reflexivity. 

  intros s s' HI Hstep.




(* ================================================================= *)
(** ** Example: summing 1..n *)
(* ================================================================= *)

(**
   Program:
     sum ::= 0 ;;
     WHILE i != 0 DO
       sum ::= sum + i ;;
       i   ::= i - 1
     END

   Precondition:  i = n
   Postcondition: sum = n*(n+1)/2   (expressed as sum + i*(i+1)/2 = n*(n+1)/2,
                                      which is the standard loop invariant)

   We use the simpler invariant:
     sum + i*(i+1)/2 = n*(n+1)/2
   but for the purpose of this example we just verify the loop terminates
   with the invariant "sum + i*(i+1)/2 = n*(n+1)/2" preserved.

   For brevity we verify a stripped-down property: after the loop, i = 0.
*)

(** Helper: the loop body decrements i *)
Example while_i_reaches_zero :
  forall n,
  {{ fun s => s "i" = n }}
    WHILE (BNot (BEq (AVar "i") (ANum 0))) DO
      "i" ::= AMinus (AVar "i") (ANum 1)
    END
  {{ fun s => s "i" = 0 }}.
Proof.
  intro n.
  (* Use the invariant I s  :=  True  (just track i reaching 0 via the post) *)
  (* Actually we need a real invariant. Use I s := (s "i" <= n). *)
  apply hoare_consequence_post with
    (Q' := fun s => s "i" <= n /\ beval s (BNot (BEq (AVar "i") (ANum 0))) = false).
  - apply hoare_consequence_pre with (P' := fun s => s "i" <= n).
    + intros s Hs. rewrite Hs. auto.
    + apply hoare_while.
      (* Body: { I /\ b } i ::= i-1 { I } *)
      apply hoare_consequence_pre with
        (P' := (fun s => s "i" <= n) [ "i" |-> AMinus (AVar "i") (ANum 1) ]).
      * intros s [HI Hb].
        unfold asgn_sub, update. simpl.
        (* beval s (BNot (BEq (AVar "i") (ANum 0))) = true means i <> 0 *)
        unfold beval in Hb. simpl in Hb.
        apply negb_true_iff in Hb.
        apply Nat.eqb_neq in Hb.
        unfold aeval. simpl.
        destruct (s "i"); [contradiction | simpl; lia].
      * apply hoare_asgn.
  - intros s [HI Hb].
    unfold beval in Hb. simpl in Hb.
    apply negb_false_iff in Hb.
    apply Nat.eqb_eq in Hb.
    exact Hb.
Qed.

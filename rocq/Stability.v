(** Stability.v — Stable Commutativity Conditions

    Def. Valid lets a waiting job w swap with *one* job o from a state
    where the entry's condition holds.  When w overtakes several jobs
    o1, o2, ... (Counterexample.v), the swap with o2 happens after o1 has
    run, so the condition checked for o2 must still hold then.

    SC_DepElim requires the jobs w overtakes to be pairwise unordered, so
    w, o1, o2 are three jobs whose conditions all hold.  [stable3] asks
    that running one of them keeps the condition between the other two.
    A condition for a pair is written φ(b, a), "b may run before a", and
    evaluated with b's state first, as DepElim evaluates it; a precedes b
    in program order, and x precedes both. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Examples.

Open Scope string_scope.
Open Scope Z_scope.

(* BEGIN core:stable *)
Definition stable3 (x a b : ncb) (φax φbx φba : cond) : Prop :=
  forall σ_gl0 σ_gl1 σ_x σ_a σ_b,
    run_ncb x σ_x σ_gl0 σ_gl1 ->
    cond_eval σ_gl0 σ_a σ_x φax = true ->
    cond_eval σ_gl0 σ_b σ_x φbx = true ->
    cond_eval σ_gl0 σ_b σ_a φba = true ->
    cond_eval σ_gl1 σ_b σ_a φba = true.
(* END core:stable *)

(** Symbolic proof of stability for loop-free NCBs, as [solve_comm]. *)
Ltac solve_stable :=
  let R := fresh "R" in
  intros ? ? ? ? ? R ? ? ?;
  apply run_ncb_lf in R; [| reflexivity]; subst;
  simpl_state; bool_hyps; subst;
  repeat (split_cmp; simpl_state; subst);
  bool_hyps; try reflexivity; exfalso; finish_arith.

(* ================================================================= *)
(** * Exchanging the Roles of a Condition *)
(* ================================================================= *)

(** An entry f⟨x̄⟩, g⟨ȳ⟩ : φ serves both orientations: [cond_swap φ] is φ
    with the two NCBs' aliases exchanged. *)
Definition cvar_swap (v : cvar) : cvar :=
  match v with VGl x => VGl x | VF x => VG x | VG x => VF x end.

Fixpoint cexp_swap (e : cexp) : cexp :=
  match e with
  | CENum n => CENum n
  | CEVar v => CEVar (cvar_swap v)
  | CEArr a e1 => CEArr a (cexp_swap e1)
  | CEPlus e1 e2 => CEPlus (cexp_swap e1) (cexp_swap e2)
  | CEMinus e1 e2 => CEMinus (cexp_swap e1) (cexp_swap e2)
  | CEMult e1 e2 => CEMult (cexp_swap e1) (cexp_swap e2)
  | CEDiv e1 e2 => CEDiv (cexp_swap e1) (cexp_swap e2)
  | CEMod e1 e2 => CEMod (cexp_swap e1) (cexp_swap e2)
  end.

Fixpoint cond_swap (φ : cond) : cond :=
  match φ with
  | CTrue => CTrue
  | CNot p => CNot (cond_swap p)
  | CAnd p q => CAnd (cond_swap p) (cond_swap q)
  | COr p q => COr (cond_swap p) (cond_swap q)
  | CEq e1 e2 => CEq (cexp_swap e1) (cexp_swap e2)
  | CLe e1 e2 => CLe (cexp_swap e1) (cexp_swap e2)
  | CLt e1 e2 => CLt (cexp_swap e1) (cexp_swap e2)
  end.

Lemma ceval_swap : forall gl sf sg e, ceval gl sf sg (cexp_swap e) = ceval gl sg sf e.
Proof.
  intros gl sf sg e. induction e as [n | [x | x | x] | a e IH | e1 IH1 e2 IH2 | e1 IH1 e2 IH2
                                     | e1 IH1 e2 IH2 | e1 IH1 e2 IH2 | e1 IH1 e2 IH2];
    simpl; try rewrite IH; try rewrite IH1, IH2; reflexivity.
Qed.

Lemma cond_eval_swap : forall gl sf sg φ,
  cond_eval gl sf sg (cond_swap φ) = cond_eval gl sg sf φ.
Proof.
  intros gl sf sg φ. induction φ; simpl;
    try rewrite IHφ; try rewrite IHφ1, IHφ2; try rewrite !ceval_swap; reflexivity.
Qed.

Lemma sound_comm_cond_swap : forall G φ f g,
  sound_comm_cond G φ f g -> sound_comm_cond G (cond_swap φ) g f.
Proof.
  intros G φ f g H σ0 σ1 σ1' σ2 σ2' σg σf R1 R2 R3 R4 Hφ x Hx.
  rewrite cond_eval_swap in Hφ. symmetry. exact (H _ _ _ _ _ _ _ R3 R4 R1 R2 Hφ x Hx).
Qed.

(* ================================================================= *)
(** * Ex. motivation *)
(* ================================================================= *)

(* BEGIN example:stable *)
(* Ex. motivation.  [mot_ncb true] is f, [mot_ncb false] is g, and
   [mot_φ b a] is the condition for "b may run before a": the entry
   f<i>, g<j> : i != j || (i == j && arr[i] > 0) as written when f runs
   first, with its roles exchanged when g runs first, and i != j between
   two instances of the same NCB. *)
Definition φ_mot_fg : cond :=
  (Fp "i" != Gp "i" \/ (Fp "i" == Gp "i" /\ "arr" !! (Fp "i") > 0))%cond.
Definition φ_mot_ii : cond := (Fp "i" != Gp "i")%cond.

Definition mot_φ (b a : bool) : cond :=
  match b, a with
  | true, false => φ_mot_fg
  | false, true => cond_swap φ_mot_fg
  | _, _ => φ_mot_ii
  end.

Section Motivation.
Variables calc compute calc2 calc3 : Z -> Z.

Definition mot_ncb (isf : bool) : ncb :=
  if isf then mot_f calc else mot_g compute calc2 calc3.

Theorem mot_valid : forall b a, valid_entry G_mot (mot_φ b a) (mot_ncb b) (mot_ncb a).
Proof. intros [|] [|]; simpl mot_φ; simpl mot_ncb; solve_entry. Qed.

(** All eight triples are stable.  For instance, f only adds x*x to
    arr[i], so arr[i] > 0 stays true; and g<c> changes only arr[c], which
    another unordered g<a> (a != c) does not read. *)
Theorem mot_stable : forall x a b,
  stable3 (mot_ncb x) (mot_ncb a) (mot_ncb b) (mot_φ a x) (mot_φ b x) (mot_φ b a).
Proof. intros [|] [|] [|]; simpl mot_φ; simpl mot_ncb; solve_stable. Qed.
End Motivation.
(* END example:stable *)

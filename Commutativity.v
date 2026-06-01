(** Commutativity.v — Stage 2 of 5: Sound Commutativity Conditions

    We formalize Def. F.3 ("Valid NCB Commutativity Condition") from the paper.

    Key ideas:
    - Variables are partitioned into "global" (shared across jobs) and "local"
      (private to one NCB execution) by a predicate [is_global].
    - [globally_eq G s1 s2]: s1 and s2 agree on all global variables.
    - [sound_comm_cond G φ sf sg]: whenever φ holds on the initial states,
      running sf then sg and running sg then sf leave the global state equal.

    We prove two lemmas about the small-step semantics needed for the example,
    then prove a concrete soundness result for Ex. 2.1 (different array indices). *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Logic.FunctionalExtensionality.
Import ListNotations.

Require Import Language.

Open Scope string_scope.

(* ================================================================= *)
(** * 1. Global/Local State Partition *)
(* ================================================================= *)

(** A predicate that marks which variables are "global" (shared). *)
Definition is_global := var -> bool.

(** Two states are "globally equal under G" when all G-marked variables agree. *)
Definition globally_eq (G : is_global) (s1 s2 : state) : Prop :=
  forall v, G v = true -> s1 v = s2 v.

Lemma globally_eq_refl : forall G s, globally_eq G s s.
Proof. intros G s v _. reflexivity. Qed.

Lemma globally_eq_sym : forall G s1 s2,
  globally_eq G s1 s2 -> globally_eq G s2 s1.
Proof. intros G s1 s2 H v Hg. symmetry. apply H. exact Hg. Qed.

(** [st_merge G local global]: for global vars use [global], otherwise use [local].
    This models σ_f ⊕ σ_gl from the paper. *)
Definition st_merge (G : is_global) (local global : state) : state :=
  fun v => if G v then global v else local v.

Lemma st_merge_global : forall G l g v,
  G v = true -> st_merge G l g v = g v.
Proof.
  intros G l g v Hg. unfold st_merge. rewrite Hg. reflexivity.
Qed.

Lemma st_merge_local : forall G l g v,
  G v = false -> st_merge G l g v = l v.
Proof.
  intros G l g v Hl. unfold st_merge. rewrite Hl. reflexivity.
Qed.

(* ================================================================= *)
(** * 2. Update Lemmas *)
(* ================================================================= *)

Lemma update_same : forall s x n,
  (x !-> n ; s) x = n.
Proof.
  intros s x n. unfold update. rewrite String.eqb_refl. reflexivity.
Qed.

Lemma update_neq : forall s x y n,
  y <> x -> (x !-> n ; s) y = s y.
Proof.
  intros s x y n Hne. unfold update.
  rewrite <- String.eqb_neq in Hne. rewrite Hne. reflexivity.
Qed.

(** Updates to different variables commute. *)
Lemma update_comm : forall s x y vx vy,
  x <> y ->
  (x !-> vx ; y !-> vy ; s) = (y !-> vy ; x !-> vx ; s).
Proof.
  intros s x y vx vy Hne.
  extensionality v.
  unfold update.
  destruct (String.eqb v x) eqn:Hvx;
  destruct (String.eqb v y) eqn:Hvy; try reflexivity.
  - apply String.eqb_eq in Hvx. apply String.eqb_eq in Hvy.
    subst. contradiction.
Qed.

(* ================================================================= *)
(** * 3. Reduction Lemmas for Simple Commands *)
(* ================================================================= *)

(** SKIP has no outgoing steps. *)
Lemma skip_no_step : forall c' s s',
  ~ ⟨ SKIP , s ⟩ ↝ ⟨ c' , s' ⟩.
Proof.
  intros c' s s' H. inversion H.
Qed.

(** Any multi-step from SKIP to SKIP is the identity on state. *)
Lemma skip_multi_refl : forall s s',
  ⟨ SKIP , s ⟩ ↝* ⟨ SKIP , s' ⟩ -> s' = s.
Proof.
  intros s s' H.
  inversion H; subst.
  - reflexivity.
  - exfalso. eapply skip_no_step. eassumption.
Qed.

(** An assignment always reduces to SKIP with a specific state update.
    [inversion H; subst] auto-closes the MS_Refl case (x ::= a ≠ SKIP),
    leaving only the MS_Step case. *)
Lemma asgn_reduces_to : forall x a s s',
  ⟨ x ::= a , s ⟩ ↝* ⟨ SKIP , s' ⟩ ->
  s' = (x !-> aeval s a ; s).
Proof.
  intros x a s s' H.
  inversion H; subst.
  inversion H0; subst.
  apply skip_multi_refl. exact H1.
Qed.

(** An NCB whose body is a single assignment reduces similarly. *)
Lemma ncb_asgn_reduces_to : forall lbl ps x a s s',
  ⟨ CNCB lbl ps (x ::= a) , s ⟩ ↝* ⟨ SKIP , s' ⟩ ->
  s' = (x !-> aeval s a ; s).
Proof.
  intros lbl ps x a s s' H.
  inversion H; subst.
  inversion H0; subst.
  apply asgn_reduces_to. exact H1.
Qed.

(* ================================================================= *)
(** * 4. Sound Commutativity Condition (Def. F.3) *)
(* ================================================================= *)

(** [sound_comm_cond G φ sf sg] says: whenever φ holds on the initial triple
    (σ_gl, σ_f, σ_g), running sf then sg and running sg then sf agree on all
    global variables.

    σ_f and σ_g are the starting local states for each NCB.
    st_merge G σ_f σ_gl0 gives the combined state for running sf:
      - global variables come from σ_gl0
      - local variables come from σ_f

    After sf finishes, the new global state is embedded in s1;
    st_merge G σ_g s1 gives the combined state for sg, picking up the
    updated global values from s1.  *)
Definition sound_comm_cond
    (G   : is_global)
    (φ   : state -> state -> state -> bool)
    (sf  : cmd)
    (sg  : cmd) : Prop :=
  forall σ_gl0 σ_f σ_g,
    φ σ_gl0 σ_f σ_g = true ->
    forall s1 s2 s1' s2',
      (* Order 1: sf first, then sg *)
      ⟨ sf , st_merge G σ_f σ_gl0 ⟩ ↝* ⟨ SKIP , s1  ⟩ ->
      ⟨ sg , st_merge G σ_g s1    ⟩ ↝* ⟨ SKIP , s2  ⟩ ->
      (* Order 2: sg first, then sf *)
      ⟨ sg , st_merge G σ_g σ_gl0 ⟩ ↝* ⟨ SKIP , s1' ⟩ ->
      ⟨ sf , st_merge G σ_f s1'   ⟩ ↝* ⟨ SKIP , s2' ⟩ ->
      globally_eq G s2 s2'.

(* ================================================================= *)
(** * 5. Example: Different Array Indices Commute *)
(* ================================================================= *)

(** From Ex. 2.1 (paper):  when jobs operate on different array indices
    i ≠ j, their NCB bodies commute.

    Concrete instance:
      sf (label f, index 0):  arr0 := arr0 + 4
      sg (label g, index 1):  arr1 := arr1 - 1
    These write to disjoint global variables, so they always commute. *)

(** Global variable predicate: arr0 and arr1 are global. *)
Definition G_arr01 : is_global := fun v =>
  orb (String.eqb v "arr0") (String.eqb v "arr1").

(** sf body: arr0 := arr0 + 4  (Task 2, index 0) *)
Definition sf_body : cmd :=
  CNCB "f" ["i"; "arr"] ("arr0" ::= APlus (AVar "arr0") (ANum 4)).

(** sg body: arr1 := arr1 - 1  (Task 3, index 1) *)
Definition sg_body : cmd :=
  CNCB "g" ["i"; "arr"] ("arr1" ::= AMinus (AVar "arr1") (ANum 1)).

(** arr0 and arr1 are distinct. *)
Lemma arr0_neq_arr1 : "arr0" <> "arr1".
Proof. discriminate. Qed.

(** Key helper: arr0 is global in G_arr01. *)
Lemma G_arr0 : G_arr01 "arr0" = true.
Proof. unfold G_arr01. simpl. reflexivity. Qed.

Lemma G_arr1 : G_arr01 "arr1" = true.
Proof. unfold G_arr01. simpl. reflexivity. Qed.

(** The soundness proof.  φ = fun _ _ _ => true (always commute).
    We use the reduction lemmas to pin down s1, s2, s1', s2', then
    verify globally_eq G_arr01 s2 s2' variable by variable. *)
Theorem ex21_different_indices_commute :
  sound_comm_cond G_arr01 (fun _ _ _ => true) sf_body sg_body.
Proof.
  unfold sound_comm_cond.
  intros σ_gl0 σ_f σ_g _ s1 s2 s1' s2' Hf Hgf Hg Hfg.

  (* Determine s1: sf from st_merge G σ_f σ_gl0 *)
  apply ncb_asgn_reduces_to in Hf.
  (* Determine s2: sg from st_merge G σ_g s1 *)
  apply ncb_asgn_reduces_to in Hgf.
  (* Determine s1': sg from st_merge G σ_g σ_gl0 *)
  apply ncb_asgn_reduces_to in Hg.
  (* Determine s2': sf from st_merge G σ_f s1' *)
  apply ncb_asgn_reduces_to in Hfg.

  (* Substitute concrete states *)
  subst s1. subst s2. subst s1'. subst s2'.
  simpl aeval.

  (* Unfold globally_eq: must show agreement on all global vars *)
  intros v Hgv.
  unfold G_arr01 in Hgv.
  apply orb_true_iff in Hgv.
  destruct Hgv as [H0 | H1].

  - (* Case v = "arr0" *)
    apply String.eqb_eq in H0. subst v.
    (* LHS: s2 "arr0" *)
    rewrite update_neq by exact arr0_neq_arr1.   (* arr1-update doesn't affect arr0 *)
    rewrite st_merge_global by apply G_arr0.
    rewrite update_same.
    rewrite st_merge_global by apply G_arr0.
    (* RHS: s2' "arr0" *)
    rewrite update_same.
    rewrite st_merge_global by apply G_arr0.
    rewrite update_neq by exact arr0_neq_arr1.   (* arr1-update in s1' doesn't affect arr0 *)
    rewrite st_merge_global by apply G_arr0.
    reflexivity.

  - (* Case v = "arr1" *)
    apply String.eqb_eq in H1. subst v.
    (* LHS: s2 "arr1" *)
    rewrite update_same.
    rewrite st_merge_global by apply G_arr1.
    rewrite update_neq by (apply not_eq_sym; exact arr0_neq_arr1). (* arr0-update doesn't affect arr1 *)
    rewrite st_merge_global by apply G_arr1.
    (* RHS: s2' "arr1" *)
    rewrite update_neq by (apply not_eq_sym; exact arr0_neq_arr1).
    rewrite st_merge_global by apply G_arr1.
    rewrite update_same.
    rewrite st_merge_global by apply G_arr1.
    reflexivity.
Qed.

(* ================================================================= *)
(** * 6. Connection to test.v's commute_cond *)
(* ================================================================= *)

(** [test.v] defines [commute_cond c1 c2 p] (big-step, flat state, whole-state equality).
    [sound_comm_cond] refines this in three ways:
      (a) small-step semantics (matching the paper's formal model)
      (b) separate local states σ_f / σ_g for each NCB, combined via st_merge
      (c) only requires agreement on global variables, not the full state

    The relationship: if [sound_comm_cond G (fun _ _ _ => true) sf sg] holds
    and G = fun _ => true (all vars global), then the two NCBs commute in the
    flat-state sense as well. *)

(* ================================================================= *)
(** * 7. What's next: Stage 3 (Jobs.v) *)
(* ================================================================= *)

(** Stage 3 will define:
    - [job_id], [task_id], [job] (jid, tid, lstate, body)
    - [task] (tid, body, deps), [task_list]
    - [config] = (J^R, J^W, gstate, task_list)
    - The 6 transition rules as [Inductive config_step : config -> config -> Prop]
      (local, terminate, waitnewtask, depelim, finishwait, forktask)

    [sound_comm_cond] from this file will be used in [depelim]: a waiting job
    may drop a commutative dependency on job j when
      φ(current_gstate, j.lstate, waiting_job.lstate) = true
    and [sound_comm_cond G φ j.body waiting_job.body] holds. *)

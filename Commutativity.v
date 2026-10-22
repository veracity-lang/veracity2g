(** Commutativity.v — Stage 2 of 5: Sound Commutativity Conditions

    We formalize Def. F.3 ("Valid NCB Commutativity Condition") from the paper.

    Key ideas:
    - Variables are partitioned into "global" (shared across jobs) and "local"
      (private to one NCB execution) by a predicate [is_global].
    - [globally_eq G s1 s2]: s1 and s2 agree on all global variables.
    - [flat_sound_comm_cond G φ sf sg]: whenever φ holds on the initial states,
      running sf then sg and running sg then sf leave the global state equal.

    We prove two lemmas about the small-step semantics needed for the example,
    then prove a concrete soundness result for Ex. 2.1 (different array indices). *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Stdlib Require Import Lia.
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

(** [flat_sound_comm_cond G φ sf sg] says: whenever φ holds on the initial triple
    (σ_gl, σ_f, σ_g), running sf then sg and running sg then sf agree on all
    global variables.

    σ_f and σ_g are the starting local states for each NCB.
    st_merge G σ_f σ_gl0 gives the combined state for running sf:
      - global variables come from σ_gl0
      - local variables come from σ_f

    After sf finishes, the new global state is embedded in s1;
    st_merge G σ_g s1 gives the combined state for sg, picking up the
    updated global values from s1.  *)
Definition flat_sound_comm_cond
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
  flat_sound_comm_cond G_arr01 (fun _ _ _ => true) sf_body sg_body.
Proof.
  unfold flat_sound_comm_cond.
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
    [flat_sound_comm_cond] refines this in three ways:
      (a) small-step semantics (matching the paper's formal model)
      (b) separate local states σ_f / σ_g for each NCB, combined via st_merge
      (c) only requires agreement on global variables, not the full state

    The relationship: if [flat_sound_comm_cond G (fun _ _ _ => true) sf sg] holds
    and G = fun _ => true (all vars global), then the two NCBs commute in the
    flat-state sense as well. *)

(* ================================================================= *)
(** * 7. NCB Declarations, Frames, and σ_l ⊕ σ_gl *)
(* ================================================================= *)

(** Sections 7–13 follow the state partition of Sec. 4 (Def. var-assoc,
    Def. Valid, and rules W1/W2).  Sections 4–5 above are the earlier flat
    version, kept until Jobs.v and Linearization.v are ported. *)

(** An NCB [f⟨x̄⟩{s}] together with the scoping facts that the paper reads
    off the program text (Def. var-assoc):
      [n_params] — x̄, the parameters; only these may appear in φ
      [n_inputs] — In_f, variables declared outside the body but not in
                   Vars_gl (e.g. in an enclosing loop body); read-only by (W2)
      [n_locals] — variables declared inside the body
    The language has no declarations, so [n_locals] is listed explicitly.
    Vars_gl is the [is_global] predicate [G] of the pair. *)
Record ncb : Type := {
  n_label  : ncb_label;
  n_params : list var;
  n_inputs : list var;
  n_locals : list var;
  n_body   : cmd
}.

Definition ncb_cmd (n : ncb) : cmd := CNCB (n_label n) (n_params n) (n_body n).

(** The frame: the variables held by the fragment-local state while the
    body runs.  Everything else lives in the shared state. *)
Definition frame (n : ncb) : list var := n_params n ++ n_inputs n ++ n_locals n.

Definition memb (x : var) (D : list var) : bool := existsb (String.eqb x) D.

Lemma memb_In : forall x D, memb x D = true <-> In x D.
Proof.
  intros x D. unfold memb. rewrite existsb_exists. split.
  - intros [y [Hy Heq]]. apply String.eqb_eq in Heq. subst. exact Hy.
  - intros H. exists x. split; [exact H | apply String.eqb_refl].
Qed.

Lemma memb_false : forall x D, memb x D = false <-> ~ In x D.
Proof.
  intros x D. rewrite <- memb_In. split; intros H.
  - intros H'. rewrite H in H'. discriminate.
  - destruct (memb x D); [exfalso; apply H; reflexivity | reflexivity].
Qed.

Lemma frame_params_inputs : forall n x,
  In x (n_params n ++ n_inputs n) -> In x (frame n).
Proof.
  intros n x H. unfold frame. rewrite app_assoc. apply in_or_app. left. exact H.
Qed.

Lemma frame_locals : forall n x, In x (n_locals n) -> In x (frame n).
Proof.
  intros n x H. unfold frame. apply in_or_app. right. apply in_or_app. right. exact H.
Qed.

(** [merge D l g] is σ_l ⊕ σ_gl: the local state takes precedence on the
    frame [D] (parameters shadow outer variables) and the shared state
    supplies everything else.  Unlike [st_merge], a parameter that names a
    Vars_gl variable (e.g. a loop index declared in main) reads the
    instance's snapshot, not the current shared value. *)
Definition merge (D : list var) (l g : state) : state :=
  fun v => if memb v D then l v else g v.

(** σ↾D, with 0 outside D. *)
Definition restrict (D : list var) (s : state) : state :=
  fun v => if memb v D then s v else 0.

Definition restrict_gl (G : is_global) (s : state) : state :=
  fun v => if G v then s v else 0.

(* ================================================================= *)
(** * 8. Running an NCB *)
(* ================================================================= *)

(** [run_ncb n σ_l σ_gl σ_gl'] is the paper's
      ⟨s, σ_l ⊕ σ_gl⟩ ↝* ⟨skip, σ_l' ⊕ σ_gl'⟩.
    The body runs on the merged state s.  Splitting the final state s'
    back up, σ_l' = s'↾frame is discarded, and σ_gl' keeps the old shared
    values on the frame (they were shadowed) and takes s' elsewhere. *)
Definition run_ncb (n : ncb) (σ_l σ_gl σ_gl' : state) : Prop :=
  exists s',
    ⟨ ncb_cmd n , merge (frame n) σ_l σ_gl ⟩ ↝* ⟨ SKIP , s' ⟩ /\
    σ_gl' = merge (frame n) σ_gl s'.

Lemma ncb_reduces : forall lbl ps body s s',
  ⟨ CNCB lbl ps body , s ⟩ ↝* ⟨ SKIP , s' ⟩ ->
  ⟨ body , s ⟩ ↝* ⟨ SKIP , s' ⟩.
Proof.
  intros lbl ps body s s' H.
  inversion H; subst. inversion H0; subst. exact H1.
Qed.

Lemma if_reduces : forall b c1 c2 s s',
  ⟨ IF b THEN c1 ELSE c2 END , s ⟩ ↝* ⟨ SKIP , s' ⟩ ->
  ⟨ if beval s b then c1 else c2 , s ⟩ ↝* ⟨ SKIP , s' ⟩.
Proof.
  intros b c1 c2 s s' H.
  inversion H; subst. inversion H0; subst;
    match goal with Hb : beval _ _ = _ |- _ => rewrite Hb end; exact H1.
Qed.

(* ================================================================= *)
(** * 9. Well-formedness: (W1) and (W2) *)
(* ================================================================= *)

(** (W1) parameters are read-only: neither body assigns a parameter of the pair. *)
Definition W1 (f g : ncb) : Prop :=
  forall x, In x (writes (n_body f) ++ writes (n_body g)) ->
            ~ In x (n_params f ++ n_params g).

(** (W2) no other non-shared writes: every variable the body assigns is
    declared in the body or belongs to Vars_gl. *)
Definition W2 (G : is_global) (n : ncb) : Prop :=
  forall x, In x (writes (n_body n)) -> G x = true \/ In x (n_locals n).

(** Scoping facts that hold by construction in Def. var-assoc: In_f lies
    outside Vars_gl, and a body-declared variable is neither a parameter
    nor an input. *)
Definition scoped (G : is_global) (n : ncb) : Prop :=
  (forall x, In x (n_inputs n) -> G x = false) /\
  (forall x, In x (n_locals n) -> ~ In x (n_params n ++ n_inputs n)).

Definition wf_pair (G : is_global) (f g : ncb) : Prop :=
  W1 f g /\ W2 G f /\ W2 G g /\ scoped G f /\ scoped G g.

Lemma W1_left : forall f g, W1 f g ->
  forall x, In x (writes (n_body f)) -> ~ In x (n_params f).
Proof.
  intros f g H x Hw Hp. apply (H x); apply in_or_app; left; assumption.
Qed.

Lemma W1_right : forall f g, W1 f g ->
  forall x, In x (writes (n_body g)) -> ~ In x (n_params g).
Proof.
  intros f g H x Hw Hp. apply (H x); apply in_or_app; right; assumption.
Qed.

(** The fragment-local state is read-only: at the end of the body, the
    parameters and inputs still hold their entry values.  So σ_f↾(x̄ ∪ In_f)
    is the same snapshot before, during, and after the run, and a condition
    may be evaluated on it after the job has started. *)
Lemma ncb_readonly : forall G n σ_l σ_gl s',
  (forall x, In x (writes (n_body n)) -> ~ In x (n_params n)) ->
  W2 G n -> scoped G n ->
  ⟨ ncb_cmd n , merge (frame n) σ_l σ_gl ⟩ ↝* ⟨ SKIP , s' ⟩ ->
  forall x, In x (n_params n ++ n_inputs n) -> s' x = σ_l x.
Proof.
  intros G n σ_l σ_gl s' HW1 HW2 [Hin Hloc] Hrun x Hx.
  assert (Hm : memb x (frame n) = true).
  { apply memb_In. apply frame_params_inputs. exact Hx. }
  rewrite (multi_step_unwritten _ _ _ _ x Hrun).
  - unfold merge. rewrite Hm. reflexivity.
  - unfold ncb_cmd. simpl. intros Hw.
    apply in_app_or in Hx as [Hp | Hi].
    + exact (HW1 x Hw Hp).
    + destruct (HW2 x Hw) as [Hg | Hl].
      * rewrite (Hin x Hi) in Hg. discriminate.
      * exact (Hloc x Hl (in_or_app _ _ _ (or_intror Hi))).
Qed.

(** Every write that outlives the fragment lands in Vars_gl: outside G,
    the shared state is unchanged. *)
Lemma ncb_writes_only_global : forall G n σ_l σ_gl σ_gl',
  W2 G n -> run_ncb n σ_l σ_gl σ_gl' ->
  forall x, G x = false -> σ_gl' x = σ_gl x.
Proof.
  intros G n σ_l σ_gl σ_gl' HW2 [s' [Hrun ->]] x Hg.
  unfold merge at 1. destruct (memb x (frame n)) eqn:Hm; [reflexivity |].
  rewrite (multi_step_unwritten _ _ _ _ x Hrun).
  - unfold merge. rewrite Hm. reflexivity.
  - unfold ncb_cmd. simpl. intros Hw.
    destruct (HW2 x Hw) as [Hg' | Hl].
    + rewrite Hg in Hg'. discriminate.
    + apply memb_false in Hm. apply Hm. apply frame_locals. exact Hl.
Qed.

(* ================================================================= *)
(** * 10. Commutativity Conditions and the State Triple Π *)
(* ================================================================= *)

(** Variables of a condition, tagged by the component they are associated
    with (Def. var-assoc).  [VF x] is the positional alias a_k of f's
    parameter x = x_k, and [VG y] that of g's parameter y. *)
Inductive cvar : Type :=
  | VGl : var -> cvar
  | VF  : var -> cvar
  | VG  : var -> cvar.

Inductive cexp : Type :=
  | CENum   : nat -> cexp
  | CEVar   : cvar -> cexp
  | CEPlus  : cexp -> cexp -> cexp
  | CEMinus : cexp -> cexp -> cexp
  | CEMult  : cexp -> cexp -> cexp.

Inductive cond : Type :=
  | CTrue : cond
  | CNot  : cond -> cond
  | COr   : cond -> cond -> cond
  | CEq   : cexp -> cexp -> cond
  | CLe   : cexp -> cexp -> cond.

(** Def. "Commutativity specification semantics". *)
Definition cvar_eval (gl sf sg : state) (v : cvar) : nat :=
  match v with
  | VGl x => gl x
  | VF x  => sf x
  | VG x  => sg x
  end.

Fixpoint ceval (gl sf sg : state) (e : cexp) : nat :=
  match e with
  | CENum n       => n
  | CEVar v       => cvar_eval gl sf sg v
  | CEPlus e1 e2  => ceval gl sf sg e1 + ceval gl sf sg e2
  | CEMinus e1 e2 => ceval gl sf sg e1 - ceval gl sf sg e2
  | CEMult e1 e2  => ceval gl sf sg e1 * ceval gl sf sg e2
  end.

Fixpoint cond_eval (gl sf sg : state) (φ : cond) : bool :=
  match φ with
  | CTrue     => true
  | CNot p    => negb (cond_eval gl sf sg p)
  | COr p q   => orb (cond_eval gl sf sg p) (cond_eval gl sf sg q)
  | CEq e1 e2 => Nat.eqb (ceval gl sf sg e1) (ceval gl sf sg e2)
  | CLe e1 e2 => Nat.leb (ceval gl sf sg e1) (ceval gl sf sg e2)
  end.

(** Variable association: VGl names a Vars_gl variable, VF/VG a parameter.
    (φ is ill-formed otherwise.) *)
Definition cvar_ok (G : is_global) (f g : ncb) (v : cvar) : Prop :=
  match v with
  | VGl x => G x = true
  | VF x  => In x (n_params f)
  | VG x  => In x (n_params g)
  end.

Fixpoint cexp_ok (G : is_global) (f g : ncb) (e : cexp) : Prop :=
  match e with
  | CENum _ => True
  | CEVar v => cvar_ok G f g v
  | CEPlus e1 e2 | CEMinus e1 e2 | CEMult e1 e2 =>
      cexp_ok G f g e1 /\ cexp_ok G f g e2
  end.

Fixpoint cond_ok (G : is_global) (f g : ncb) (φ : cond) : Prop :=
  match φ with
  | CTrue => True
  | CNot p => cond_ok G f g p
  | COr p q => cond_ok G f g p /\ cond_ok G f g q
  | CEq e1 e2 | CLe e1 e2 => cexp_ok G f g e1 /\ cexp_ok G f g e2
  end.

(** The state triple
      Π(σ, σ_in^f, σ_in^g) = (σ↾Vars_gl, σ_in^f↾(x̄ ∪ In_f), σ_in^g↾(ȳ ∪ In_g)). *)
Definition Pi (G : is_global) (f g : ncb) (σ σ_in_f σ_in_g : state)
  : state * state * state :=
  (restrict_gl G σ,
   restrict (n_params f ++ n_inputs f) σ_in_f,
   restrict (n_params g ++ n_inputs g) σ_in_g).

Definition cond_holds (φ : cond) (t : state * state * state) : bool :=
  match t with (gl, sf, sg) => cond_eval gl sf sg φ end.

Lemma ceval_Pi : forall G f g σ σf σg e,
  cexp_ok G f g e ->
  ceval (restrict_gl G σ)
        (restrict (n_params f ++ n_inputs f) σf)
        (restrict (n_params g ++ n_inputs g) σg) e
  = ceval σ σf σg e.
Proof.
  intros G f g σ σf σg e.
  induction e as [n | v | e1 IH1 e2 IH2 | e1 IH1 e2 IH2 | e1 IH1 e2 IH2];
    simpl; intros Hok.
  - reflexivity.
  - destruct v as [x | x | x]; simpl in *; unfold restrict_gl, restrict.
    + rewrite Hok. reflexivity.
    + assert (H : memb x (n_params f ++ n_inputs f) = true)
        by (apply memb_In; apply in_or_app; left; exact Hok).
      rewrite H. reflexivity.
    + assert (H : memb x (n_params g ++ n_inputs g) = true)
        by (apply memb_In; apply in_or_app; left; exact Hok).
      rewrite H. reflexivity.
  - destruct Hok. rewrite IH1, IH2 by assumption. reflexivity.
  - destruct Hok. rewrite IH1, IH2 by assumption. reflexivity.
  - destruct Hok. rewrite IH1, IH2 by assumption. reflexivity.
Qed.

(** A well-associated condition sees only Π: evaluating it on the full
    states or on the state triple gives the same answer. *)
Lemma cond_holds_Pi : forall G f g σ σf σg φ,
  cond_ok G f g φ ->
  cond_holds φ (Pi G f g σ σf σg) = cond_eval σ σf σg φ.
Proof.
  intros G f g σ σf σg φ. unfold Pi, cond_holds.
  induction φ as [| p IH | p IHp q IHq | e1 e2 | e1 e2]; simpl; intros Hok.
  - reflexivity.
  - rewrite IH by exact Hok. reflexivity.
  - destruct Hok. rewrite IHp, IHq by assumption. reflexivity.
  - destruct Hok. rewrite !ceval_Pi by assumption. reflexivity.
  - destruct Hok. rewrite !ceval_Pi by assumption. reflexivity.
Qed.

(* ================================================================= *)
(** * 11. Sound Commutativity Condition (Def. Valid) *)
(* ================================================================= *)

(** Def. "Valid NCB Commutativity Condition", with σ_gl^0 … σ_gl^2' as in
    the paper.  The fragment-local final states are discarded by
    [run_ncb]; agreement is required on Vars_gl. *)
Definition sound_comm_cond (G : is_global) (φ : cond) (f g : ncb) : Prop :=
  forall σ_gl0 σ_gl1 σ_gl1' σ_gl2 σ_gl2' σ_f σ_g,
    run_ncb f σ_f σ_gl0  σ_gl1  ->
    run_ncb g σ_g σ_gl1  σ_gl2  ->
    run_ncb g σ_g σ_gl0  σ_gl1' ->
    run_ncb f σ_f σ_gl1' σ_gl2' ->
    cond_eval σ_gl0 σ_f σ_g φ = true ->
    globally_eq G σ_gl2 σ_gl2'.

(** Under (W2), agreement on Vars_gl is agreement on the whole shared state:
    nothing outside Vars_gl outlives either fragment.  This is why
    discarding σ_f', σ_g', σ_f'', σ_g'' loses nothing (cf. §13). *)
Theorem sound_comm_cond_shared_eq : forall G φ f g,
  W2 G f -> W2 G g -> sound_comm_cond G φ f g ->
  forall σ_gl0 σ_gl1 σ_gl1' σ_gl2 σ_gl2' σ_f σ_g,
    run_ncb f σ_f σ_gl0  σ_gl1  ->
    run_ncb g σ_g σ_gl1  σ_gl2  ->
    run_ncb g σ_g σ_gl0  σ_gl1' ->
    run_ncb f σ_f σ_gl1' σ_gl2' ->
    cond_eval σ_gl0 σ_f σ_g φ = true ->
    σ_gl2 = σ_gl2'.
Proof.
  intros G φ f g HW2f HW2g Hsound σ_gl0 σ_gl1 σ_gl1' σ_gl2 σ_gl2' σ_f σ_g
         H1 H2 H3 H4 Hφ.
  extensionality x. destruct (G x) eqn:Hg.
  - exact (Hsound _ _ _ _ _ _ _ H1 H2 H3 H4 Hφ x Hg).
  - rewrite (ncb_writes_only_global G g _ _ _ HW2g H2 x Hg).
    rewrite (ncb_writes_only_global G f _ _ _ HW2f H1 x Hg).
    rewrite (ncb_writes_only_global G f _ _ _ HW2f H4 x Hg).
    rewrite (ncb_writes_only_global G g _ _ _ HW2g H3 x Hg).
    reflexivity.
Qed.

(* ================================================================= *)
(** * 12. Example: Loop Index as a Shadowed Parameter *)
(* ================================================================= *)

(** Two fragments indexed by a loop variable [i] that is declared in main,
    so [i] ∈ Vars_gl and is also each fragment's parameter:
      f⟨i⟩: { arr[i] = arr[i] + 4; }     g⟨i⟩: { arr[i] = arr[i] - 1; }
    with a two-cell array (out-of-range indices do nothing) and condition
    f⟨i⟩, g⟨i'⟩ : i != i'.  Subtraction on nat truncates, so the bodies do
    NOT commute on the same index; the condition is needed.

    Each body reads the snapshot σ_f(i), σ_g(i) through [merge], which is
    what the condition talks about.  With [st_merge] (global wins) both
    bodies would read the shared i and the condition would be unsound. *)

Definition idx_body (op : aexp -> aexp) : cmd :=
  CIf (BEq (AVar "i") (ANum 0)) ("arr0" ::= op (AVar "arr0"))
      (CIf (BEq (AVar "i") (ANum 1)) ("arr1" ::= op (AVar "arr1")) SKIP).

Definition idx_effect (op : aexp -> aexp) (s : state) : state :=
  if Nat.eqb (s "i") 0 then ("arr0" !-> aeval s (op (AVar "arr0")) ; s)
  else if Nat.eqb (s "i") 1 then ("arr1" !-> aeval s (op (AVar "arr1")) ; s)
  else s.

Lemma idx_run : forall op s s',
  ⟨ idx_body op , s ⟩ ↝* ⟨ SKIP , s' ⟩ -> s' = idx_effect op s.
Proof.
  intros op s s' H. unfold idx_body in H. unfold idx_effect.
  apply if_reduces in H. cbn [beval aeval] in H.
  destruct (Nat.eqb (s "i") 0).
  - apply asgn_reduces_to in H. exact H.
  - apply if_reduces in H. cbn [beval aeval] in H.
    destruct (Nat.eqb (s "i") 1).
    + apply asgn_reduces_to in H. exact H.
    + apply skip_multi_refl in H. exact H.
Qed.

Definition plus4  (a : aexp) : aexp := APlus a (ANum 4).
Definition minus1 (a : aexp) : aexp := AMinus a (ANum 1).

Definition ex_f : ncb := {|
  n_label := "f"; n_params := ["i"]; n_inputs := []; n_locals := [];
  n_body := idx_body plus4 |}.

Definition ex_g : ncb := {|
  n_label := "g"; n_params := ["i"]; n_inputs := []; n_locals := [];
  n_body := idx_body minus1 |}.

Definition G_ex : is_global := fun v =>
  orb (String.eqb v "i") (orb (String.eqb v "arr0") (String.eqb v "arr1")).

(** f⟨i⟩, g⟨i'⟩ : i != i' *)
Definition φ_ex : cond := CNot (CEq (CEVar (VF "i")) (CEVar (VG "i"))).

Lemma G_ex_cases : forall v, G_ex v = true -> v = "i" \/ v = "arr0" \/ v = "arr1".
Proof.
  intros v Hv. unfold G_ex in Hv.
  repeat rewrite orb_true_iff in Hv. repeat rewrite String.eqb_eq in Hv. exact Hv.
Qed.

Lemma ex_wf : wf_pair G_ex ex_f ex_g.
Proof.
  unfold wf_pair, W1, W2, scoped.
  repeat split; intros x Hx; cbn in Hx; try contradiction.
  - intros Hp. cbn in Hp. intuition (subst; discriminate).
  - left. intuition (subst; reflexivity).
  - left. intuition (subst; reflexivity).
Qed.

Lemma φ_ex_ok : cond_ok G_ex ex_f ex_g φ_ex.
Proof. cbn. split; left; reflexivity. Qed.

Theorem ex_sound : sound_comm_cond G_ex φ_ex ex_f ex_g.
Proof.
  intros σ0 σ1 σ1' σ2 σ2' σf σg
         [s1 [R1 ->]] [s2 [R2 ->]] [s3 [R3 ->]] [s4 [R4 ->]] Hφ.
  apply ncb_reduces, idx_run in R1. subst s1.
  apply ncb_reduces, idx_run in R2. subst s2.
  apply ncb_reduces, idx_run in R3. subst s3.
  apply ncb_reduces, idx_run in R4. subst s4.
  cbn in Hφ. apply negb_true_iff, Nat.eqb_neq in Hφ.
  intros v Hv.
  destruct (G_ex_cases v Hv) as [-> | [-> | ->]];
    unfold merge, frame, memb, idx_effect, update, plus4, minus1; cbn;
    destruct (Nat.eqb (σf "i") 0) eqn:F0; destruct (Nat.eqb (σf "i") 1) eqn:F1;
    destruct (Nat.eqb (σg "i") 0) eqn:G0; destruct (Nat.eqb (σg "i") 1) eqn:G1;
    cbn;
    repeat match goal with
           | H : Nat.eqb _ _ = true  |- _ => apply Nat.eqb_eq in H
           | H : Nat.eqb _ _ = false |- _ => apply Nat.eqb_neq in H
           end;
    try reflexivity; lia.
Qed.

(* ================================================================= *)
(** * 13. Why (W2) Is Needed *)
(* ================================================================= *)

(** The paper's counterexample: { int k; g:{ k = arr[0]; } use(k); } with
    f:{ arr[0] = arr[0] + 1; }.  [k] is declared between the common scope
    and g, so it is neither in Vars_gl nor local to g's body.  Def. Valid
    accepts [true] (it only compares Vars_gl), yet the final [k] depends on
    the order.  (W2) rejects g. *)

Definition G_k : is_global := fun v => String.eqb v "arr0".

Definition k_f : ncb := {|
  n_label := "f"; n_params := []; n_inputs := []; n_locals := [];
  n_body := "arr0" ::= APlus (AVar "arr0") (ANum 1) |}.

Definition k_g : ncb := {|
  n_label := "g"; n_params := []; n_inputs := []; n_locals := [];
  n_body := "k" ::= AVar "arr0" |}.

Theorem k_accepted : sound_comm_cond G_k CTrue k_f k_g.
Proof.
  intros σ0 σ1 σ1' σ2 σ2' σf σg
         [s1 [R1 ->]] [s2 [R2 ->]] [s3 [R3 ->]] [s4 [R4 ->]] _.
  apply ncb_reduces, asgn_reduces_to in R1, R2, R3, R4. subst.
  intros v Hv. unfold G_k in Hv. apply String.eqb_eq in Hv. subst v.
  unfold merge, frame, memb, update. cbn. reflexivity.
Qed.

Lemma k_not_W2 : ~ W2 G_k k_g.
Proof.
  intros H. destruct (H "k") as [Hg | Hl]; cbn in *; auto; discriminate.
Qed.

Example k_order_matters :
  exists σ1 σ2 σ1' σ2',
    run_ncb k_f empty_state empty_state σ1 /\
    run_ncb k_g empty_state σ1 σ2 /\
    run_ncb k_g empty_state empty_state σ1' /\
    run_ncb k_f empty_state σ1' σ2' /\
    σ2 "k" <> σ2' "k".
Proof.
  do 4 eexists.
  split; [| split; [| split; [| split]]].
  1-4: eexists; split;
       [ eapply MS_Step; [apply S_NCB |];
         eapply MS_Step; [apply S_Asgn |]; apply MS_Refl
       | reflexivity ].
  unfold merge, frame, memb, update. cbn. discriminate.
Qed.

(* ================================================================= *)
(** * 14. What's next: Stage 3 (Jobs.v) *)
(* ================================================================= *)

(** Jobs.v and Linearization.v still use [st_merge] and
    [flat_sound_comm_cond] (§§4–5).  Porting them means: jobs carry their
    NCB, SC_Local splits the merged state with [merge (frame n)] as in
    [run_ncb], SC_ForkTask snapshots x̄ ∪ In_f, and SC_DepElim evaluates the
    specification's φ on Π(gstate, σ_l, σ_l') against the job's original NCB,
    using [ncb_readonly] to justify doing so after the job has started. *)

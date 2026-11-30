(** Commutativity.v — Stage 2 of 5: Sound Commutativity Conditions

    We formalize Def. F.3 ("Valid NCB Commutativity Condition") from the paper.

    Key ideas:
    - Variables are partitioned into "global" (shared across jobs) and "local"
      (private to one NCB execution) by a predicate [is_global].
    - [globally_eq G s1 s2]: s1 and s2 agree on all global variables.
    - NCB declarations, σ_l ⊕ σ_gl ([merge]), and running an NCB ([run_ncb]).
    - Well-formedness (W1)/(W2), conditions over the partitioned state Π.
    - [sound_comm_cond G φ f g]: Def. Valid.
    - Decision procedures and the [solve_entry] tactic used by Examples.v. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import Language.

Open Scope string_scope.
Open Scope Z_scope.

(* ================================================================= *)
(** * 1. Global/Local State Partition *)
(* ================================================================= *)

(** A predicate that marks which variable names are "global" (shared).
    An array is shared or not as a whole: location [l] is shared when
    its name [base l] is. *)
Definition is_global := var -> bool.

(** Two states are "globally equal under G" when all shared locations agree. *)
Definition globally_eq (G : is_global) (s1 s2 : state) : Prop :=
  forall l, G (base l) = true -> s1 l = s2 l.

Lemma globally_eq_refl : forall G s, globally_eq G s s.
Proof. intros G s v _. reflexivity. Qed.

Lemma globally_eq_sym : forall G s1 s2,
  globally_eq G s1 s2 -> globally_eq G s2 s1.
Proof. intros G s1 s2 H v Hg. symmetry. apply H. exact Hg. Qed.

(* ================================================================= *)
(** * 2. Update Lemmas *)
(* ================================================================= *)

Lemma update_same : forall s x n,
  (x !-> n ; s) x = n.
Proof.
  intros s x n. unfold update. rewrite loc_eqb_refl. reflexivity.
Qed.

Lemma update_neq : forall s x y n,
  y <> x -> (x !-> n ; s) y = s y.
Proof.
  intros s x y n Hne. unfold update.
  rewrite <- loc_eqb_neq in Hne. rewrite Hne. reflexivity.
Qed.

(** Updates to different variables commute. *)
Lemma update_comm : forall s x y vx vy,
  x <> y ->
  (x !-> vx ; y !-> vy ; s) = (y !-> vy ; x !-> vx ; s).
Proof.
  intros s x y vx vy Hne.
  extensionality v.
  unfold update.
  destruct (loc_eqb v x) eqn:Hvx;
  destruct (loc_eqb v y) eqn:Hvy; try reflexivity.
  - apply loc_eqb_eq in Hvx. apply loc_eqb_eq in Hvy.
    subst. contradiction.
Qed.

(* ================================================================= *)
(** * 3. Reduction Lemmas for Simple Commands *)
(* ================================================================= *)

(** ([skip_no_step] is in Language.v.) *)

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
(** * 7. NCB Declarations, Frames, and σ_l ⊕ σ_gl *)
(* ================================================================= *)

(** These sections follow the state partition of Sec. 4 (Def. var-assoc,
    Def. Valid, and rules W1/W2). *)

(** An NCB [f⟨x̄⟩{s}] together with the scoping facts that the paper reads
    off the program text (Def. var-assoc):
      [n_params] — x̄, the parameters; only these may appear in φ
      [n_inputs] — In_f, variables declared outside the body but not in
                   Vars_gl (e.g. in an enclosing loop body); read-only by (W2)
      [n_locals] — variables declared inside the body
    The language has no declarations, so [n_locals] is listed explicitly.
    Vars_gl is the [is_global] predicate [G] of the pair. *)
(* BEGIN core:ncb *)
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
(* END core:ncb *)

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
    supplies everything else.  A parameter that names a Vars_gl variable
    (e.g. a loop index declared in main) reads the instance's snapshot,
    not the current shared value. *)
(* BEGIN core:merge *)
Definition merge (D : list var) (l g : state) : state :=
  fun v => if memb (base v) D then l v else g v.
(* END core:merge *)

(** σ↾D, with 0 outside D. *)
Definition restrict (D : list var) (s : state) : state :=
  fun v => if memb (base v) D then s v else 0.

Definition restrict_gl (G : is_global) (s : state) : state :=
  fun v => if G (base v) then s v else 0.

(* ================================================================= *)
(** * 8. Running an NCB *)
(* ================================================================= *)

(** [run_ncb n σ_l σ_gl σ_gl'] is the paper's
      ⟨s, σ_l ⊕ σ_gl⟩ ↝* ⟨skip, σ_l' ⊕ σ_gl'⟩.
    The body runs on the merged state s.  Splitting the final state s'
    back up, σ_l' = s'↾frame is discarded, and σ_gl' keeps the old shared
    values on the frame (they were shadowed) and takes s' elsewhere. *)
(* BEGIN core:run *)
Definition run_ncb (n : ncb) (σ_l σ_gl σ_gl' : state) : Prop :=
  exists s',
    ⟨ ncb_cmd n , merge (frame n) σ_l σ_gl ⟩ ↝* ⟨ SKIP , s' ⟩ /\
    σ_gl' = merge (frame n) σ_gl s'.
(* END core:run *)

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

(* BEGIN core:wf *)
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
(* END core:wf *)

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
  forall l, In (base l) (n_params n ++ n_inputs n) -> s' l = σ_l l.
Proof.
  intros G n σ_l σ_gl s' HW1 HW2 [Hin Hloc] Hrun l Hx.
  assert (Hm : memb (base l) (frame n) = true).
  { apply memb_In. apply frame_params_inputs. exact Hx. }
  rewrite (multi_step_unwritten _ _ _ _ l Hrun).
  - unfold merge. rewrite Hm. reflexivity.
  - unfold ncb_cmd. simpl. intros Hw.
    apply in_app_or in Hx as [Hp | Hi].
    + exact (HW1 _ Hw Hp).
    + destruct (HW2 _ Hw) as [Hg | Hl].
      * rewrite (Hin _ Hi) in Hg. discriminate.
      * exact (Hloc _ Hl (in_or_app _ _ _ (or_intror Hi))).
Qed.

(** Every write that outlives the fragment lands in Vars_gl: outside G,
    the shared state is unchanged. *)
Lemma ncb_writes_only_global : forall G n σ_l σ_gl σ_gl',
  W2 G n -> run_ncb n σ_l σ_gl σ_gl' ->
  forall l, G (base l) = false -> σ_gl' l = σ_gl l.
Proof.
  intros G n σ_l σ_gl σ_gl' HW2 [s' [Hrun ->]] l Hg.
  unfold merge at 1. destruct (memb (base l) (frame n)) eqn:Hm; [reflexivity |].
  rewrite (multi_step_unwritten _ _ _ _ l Hrun).
  - unfold merge. rewrite Hm. reflexivity.
  - unfold ncb_cmd. simpl. intros Hw.
    destruct (HW2 _ Hw) as [Hg' | Hl].
    + rewrite Hg in Hg'. discriminate.
    + apply memb_false in Hm. apply Hm. apply frame_locals. exact Hl.
Qed.

(* ================================================================= *)
(** * 10. Commutativity Conditions and the Partitioned State Π *)
(* ================================================================= *)

(** Variables of a condition, tagged by the component they are associated
    with (Def. var-assoc).  [VF x] is the positional alias a_k of f's
    parameter x = x_k, and [VG y] that of g's parameter y. *)
(* BEGIN core:cvar *)
Inductive cvar : Type :=
  | VGl : var -> cvar
  | VF  : var -> cvar
  | VG  : var -> cvar.
(* END core:cvar *)

(** Condition expressions.  [CEArr a e] is an array read a[e]; the array
    must be shared ([cexp_ok]), as \code{arr[i]} in Ex. motivation. *)
Inductive cexp : Type :=
  | CENum   : Z -> cexp
  | CEVar   : cvar -> cexp
  | CEArr   : var -> cexp -> cexp
  | CEPlus  : cexp -> cexp -> cexp
  | CEMinus : cexp -> cexp -> cexp
  | CEMult  : cexp -> cexp -> cexp
  | CEDiv   : cexp -> cexp -> cexp
  | CEMod   : cexp -> cexp -> cexp.

Inductive cond : Type :=
  | CTrue : cond
  | CNot  : cond -> cond
  | CAnd  : cond -> cond -> cond
  | COr   : cond -> cond -> cond
  | CEq   : cexp -> cexp -> cond
  | CLe   : cexp -> cexp -> cond
  | CLt   : cexp -> cexp -> cond.

(** Def. "Commutativity specification semantics". *)
Definition cvar_eval (gl sf sg : state) (v : cvar) : Z :=
  match v with
  | VGl x => gl (LVar x)
  | VF x  => sf (LVar x)
  | VG x  => sg (LVar x)
  end.

Fixpoint ceval (gl sf sg : state) (e : cexp) : Z :=
  match e with
  | CENum n       => n
  | CEVar v       => cvar_eval gl sf sg v
  | CEArr a e1    => gl (LElem a (ceval gl sf sg e1))
  | CEPlus e1 e2  => ceval gl sf sg e1 + ceval gl sf sg e2
  | CEMinus e1 e2 => ceval gl sf sg e1 - ceval gl sf sg e2
  | CEMult e1 e2  => ceval gl sf sg e1 * ceval gl sf sg e2
  | CEDiv e1 e2   => ceval gl sf sg e1 / ceval gl sf sg e2
  | CEMod e1 e2   => ceval gl sf sg e1 mod ceval gl sf sg e2
  end.

Fixpoint cond_eval (gl sf sg : state) (φ : cond) : bool :=
  match φ with
  | CTrue     => true
  | CNot p    => negb (cond_eval gl sf sg p)
  | CAnd p q  => andb (cond_eval gl sf sg p) (cond_eval gl sf sg q)
  | COr p q   => orb (cond_eval gl sf sg p) (cond_eval gl sf sg q)
  | CEq e1 e2 => Z.eqb (ceval gl sf sg e1) (ceval gl sf sg e2)
  | CLe e1 e2 => Z.leb (ceval gl sf sg e1) (ceval gl sf sg e2)
  | CLt e1 e2 => Z.ltb (ceval gl sf sg e1) (ceval gl sf sg e2)
  end.

(** Concrete syntax for conditions, mirroring [ncb_scope]:
    [Gl x] is a Vars_gl variable, [Fp x] / [Gp x] the alias of f's / g's
    parameter [x], and [a !! e] the shared array cell a[e]. *)
Declare Scope cond_scope.
Delimit Scope cond_scope with cond.
Bind Scope cond_scope with cond cexp.
Coercion CENum : Z >-> cexp.
Definition Gl (x : var) : cexp := CEVar (VGl x).
Definition Fp (x : var) : cexp := CEVar (VF x).
Definition Gp (x : var) : cexp := CEVar (VG x).
Notation "a '+' b"   := (CEPlus a b)  (at level 50, left associativity) : cond_scope.
Notation "a '-' b"   := (CEMinus a b) (at level 50, left associativity) : cond_scope.
Notation "a '*' b"   := (CEMult a b)  (at level 40, left associativity) : cond_scope.
Notation "a '/' b"   := (CEDiv a b)   (at level 40, left associativity) : cond_scope.
Notation "a 'mod' b" := (CEMod a b)   (at level 40, no associativity) : cond_scope.
Notation "a '!!' i"  := (CEArr a i)   (at level 1, i at level 0) : cond_scope.
Notation "a '==' b"  := (CEq a b)        (at level 70, no associativity) : cond_scope.
Notation "a '!=' b"  := (CNot (CEq a b)) (at level 70, no associativity) : cond_scope.
Notation "a '<=' b"  := (CLe a b)        (at level 70, no associativity) : cond_scope.
Notation "a '<' b"   := (CLt a b)        (at level 70, no associativity) : cond_scope.
Notation "a '>' b"   := (CLt b a)        (at level 70, no associativity) : cond_scope.
Notation "a '/\' b"  := (CAnd a b) (at level 80, right associativity) : cond_scope.
Notation "a '\/' b"  := (COr a b)  (at level 85, right associativity) : cond_scope.
Notation "'~' b"     := (CNot b)   (at level 75, right associativity) : cond_scope.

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
  | CEArr a e1 => G a = true /\ cexp_ok G f g e1
  | CEPlus e1 e2 | CEMinus e1 e2 | CEMult e1 e2 | CEDiv e1 e2 | CEMod e1 e2 =>
      cexp_ok G f g e1 /\ cexp_ok G f g e2
  end.

Fixpoint cond_ok (G : is_global) (f g : ncb) (φ : cond) : Prop :=
  match φ with
  | CTrue => True
  | CNot p => cond_ok G f g p
  | CAnd p q | COr p q => cond_ok G f g p /\ cond_ok G f g q
  | CEq e1 e2 | CLe e1 e2 | CLt e1 e2 => cexp_ok G f g e1 /\ cexp_ok G f g e2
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
  induction e as [n | v | a e IH | e1 IH1 e2 IH2 | e1 IH1 e2 IH2 | e1 IH1 e2 IH2
                  | e1 IH1 e2 IH2 | e1 IH1 e2 IH2];
    simpl; intros Hok.
  - reflexivity.
  - destruct v as [x | x | x]; simpl in *; unfold restrict_gl, restrict; simpl.
    + rewrite Hok. reflexivity.
    + assert (H : memb x (n_params f ++ n_inputs f) = true)
        by (apply memb_In; apply in_or_app; left; exact Hok).
      rewrite H. reflexivity.
    + assert (H : memb x (n_params g ++ n_inputs g) = true)
        by (apply memb_In; apply in_or_app; left; exact Hok).
      rewrite H. reflexivity.
  - destruct Hok as [Ha He]. rewrite IH by exact He.
    unfold restrict_gl. simpl. rewrite Ha. reflexivity.
  - destruct Hok. rewrite IH1, IH2 by assumption. reflexivity.
  - destruct Hok. rewrite IH1, IH2 by assumption. reflexivity.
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
  induction φ as [| p IH | p IHp q IHq | p IHp q IHq | e1 e2 | e1 e2 | e1 e2];
    simpl; intros Hok.
  - reflexivity.
  - rewrite IH by exact Hok. reflexivity.
  - destruct Hok. rewrite IHp, IHq by assumption. reflexivity.
  - destruct Hok. rewrite IHp, IHq by assumption. reflexivity.
  - destruct Hok. rewrite !ceval_Pi by assumption. reflexivity.
  - destruct Hok. rewrite !ceval_Pi by assumption. reflexivity.
  - destruct Hok. rewrite !ceval_Pi by assumption. reflexivity.
Qed.

(* ================================================================= *)
(** * 11. Sound Commutativity Condition (Def. Valid) *)
(* ================================================================= *)

(** Def. "Valid NCB Commutativity Condition", with σ_gl^0 … σ_gl^2' as in
    the paper.  The fragment-local final states are discarded by
    [run_ncb]; agreement is required on Vars_gl. *)
(* BEGIN core:valid *)
Definition sound_comm_cond (G : is_global) (φ : cond) (f g : ncb) : Prop :=
  forall σ_gl0 σ_gl1 σ_gl1' σ_gl2 σ_gl2' σ_f σ_g,
    run_ncb f σ_f σ_gl0  σ_gl1  ->
    run_ncb g σ_g σ_gl1  σ_gl2  ->
    run_ncb g σ_g σ_gl0  σ_gl1' ->
    run_ncb f σ_f σ_gl1' σ_gl2' ->
    cond_eval σ_gl0 σ_f σ_g φ = true ->
    globally_eq G σ_gl2 σ_gl2'.
(* END core:valid *)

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
  extensionality x. destruct (G (base x)) eqn:Hg.
  - exact (Hsound _ _ _ _ _ _ _ H1 H2 H3 H4 Hφ x Hg).
  - rewrite (ncb_writes_only_global G g _ _ _ HW2g H2 x Hg).
    rewrite (ncb_writes_only_global G f _ _ _ HW2f H1 x Hg).
    rewrite (ncb_writes_only_global G f _ _ _ HW2f H4 x Hg).
    rewrite (ncb_writes_only_global G g _ _ _ HW2g H3 x Hg).
    reflexivity.
Qed.


(* ================================================================= *)
(** * 12. Checking Specification Entries *)
(* ================================================================= *)

(** A specification entry f⟨x̄⟩, g⟨ȳ⟩ : φ is valid when the pair is
    well-formed (Def. well-formed), φ is well-associated (Def. var-assoc),
    and φ is a sound commutativity condition (Def. Valid).  Examples.v
    proves this for the paper's examples. *)
(* BEGIN core:entry *)
Definition valid_entry (G : is_global) (φ : cond) (f g : ncb) : Prop :=
  wf_pair G f g /\ cond_ok G f g φ /\ sound_comm_cond G φ f g.

(** Vars_gl given as a list of names. *)
Definition globals (xs : list var) : is_global := fun x => memb x xs.
(* END core:entry *)

(** Decision procedures for the syntactic conditions. *)
Definition W1b (f g : ncb) : bool :=
  forallb (fun x => negb (memb x (n_params f ++ n_params g)))
          (writes (n_body f) ++ writes (n_body g)).

Definition W2b (G : is_global) (n : ncb) : bool :=
  forallb (fun x => G x || memb x (n_locals n)) (writes (n_body n)).

Definition scopedb (G : is_global) (n : ncb) : bool :=
  forallb (fun x => negb (G x)) (n_inputs n) &&
  forallb (fun x => negb (memb x (n_params n ++ n_inputs n))) (n_locals n).

Definition wf_pairb (G : is_global) (f g : ncb) : bool :=
  W1b f g && W2b G f && W2b G g && scopedb G f && scopedb G g.

Lemma W2b_sound : forall G n, W2b G n = true -> W2 G n.
Proof.
  intros G n H x Hx. unfold W2b in H. rewrite forallb_forall in H.
  apply H in Hx. apply orb_true_iff in Hx as [Hg | Hl]; [left; exact Hg |].
  right. apply memb_In. exact Hl.
Qed.

Lemma scopedb_sound : forall G n, scopedb G n = true -> scoped G n.
Proof.
  intros G n H. unfold scopedb in H. apply andb_true_iff in H as [H1 H2].
  rewrite forallb_forall in H1, H2. split.
  - intros x Hx. apply H1 in Hx. apply negb_true_iff in Hx. exact Hx.
  - intros x Hx. apply H2 in Hx. apply negb_true_iff, memb_false in Hx. exact Hx.
Qed.

Lemma wf_pairb_sound : forall G f g, wf_pairb G f g = true -> wf_pair G f g.
Proof.
  intros G f g H. unfold wf_pairb in H.
  repeat rewrite andb_true_iff in H. destruct H as [[[[H1 H2] H3] H4] H5].
  split; [| split; [apply W2b_sound; exact H2 |
           split; [apply W2b_sound; exact H3 |
           split; apply scopedb_sound; assumption]]].
  intros x Hw. unfold W1b in H1. rewrite forallb_forall in H1.
  apply H1 in Hw. apply negb_true_iff, memb_false in Hw. exact Hw.
Qed.

Definition cvar_okb (G : is_global) (f g : ncb) (v : cvar) : bool :=
  match v with
  | VGl x => G x
  | VF x  => memb x (n_params f)
  | VG x  => memb x (n_params g)
  end.

Fixpoint cexp_okb (G : is_global) (f g : ncb) (e : cexp) : bool :=
  match e with
  | CENum _ => true
  | CEVar v => cvar_okb G f g v
  | CEArr a e1 => G a && cexp_okb G f g e1
  | CEPlus e1 e2 | CEMinus e1 e2 | CEMult e1 e2 | CEDiv e1 e2 | CEMod e1 e2 =>
      cexp_okb G f g e1 && cexp_okb G f g e2
  end.

Fixpoint cond_okb (G : is_global) (f g : ncb) (φ : cond) : bool :=
  match φ with
  | CTrue => true
  | CNot p => cond_okb G f g p
  | CAnd p q | COr p q => cond_okb G f g p && cond_okb G f g q
  | CEq e1 e2 | CLe e1 e2 | CLt e1 e2 => cexp_okb G f g e1 && cexp_okb G f g e2
  end.

Lemma cexp_okb_sound : forall G f g e, cexp_okb G f g e = true -> cexp_ok G f g e.
Proof.
  intros G f g e. induction e; simpl; intros H;
    repeat rewrite andb_true_iff in H; try tauto.
  destruct c; simpl in *; try exact H; apply memb_In; exact H.
Qed.

Lemma cond_okb_sound : forall G f g φ, cond_okb G f g φ = true -> cond_ok G f g φ.
Proof.
  intros G f g φ. induction φ; simpl; intros H;
    repeat rewrite andb_true_iff in H; try tauto;
    destruct H; split; apply cexp_okb_sound; assumption.
Qed.

(** A loop-free body's run is determined by [exec]. *)
Lemma run_ncb_lf : forall n σl σg σg',
  loop_free (n_body n) = true -> run_ncb n σl σg σg' ->
  σg' = merge (frame n) σg (exec (n_body n) (merge (frame n) σl σg)).
Proof.
  intros n σl σg σg' Hlf [s' [R ->]]. apply ncb_reduces in R.
  rewrite (run_loop_free _ _ _ Hlf R). reflexivity.
Qed.

(** [run_ncb] from a concrete computation: loop-free code via [exec], code
    with loops via the fuel-bounded [run]. *)
Lemma run_ncb_exec : forall n σl σg,
  loop_free (n_body n) = true ->
  run_ncb n σl σg (merge (frame n) σg (exec (n_body n) (merge (frame n) σl σg))).
Proof.
  intros n σl σg Hlf. exists (exec (n_body n) (merge (frame n) σl σg)). split.
  - eapply MS_Step; [apply S_NCB | apply exec_correct; exact Hlf].
  - reflexivity.
Qed.

Definition run_res (fuel : nat) (c : cmd) (s : state) : state :=
  match run fuel c s with Some s' => s' | None => s end.

(** [terminates] is checked by computation ([vm_compute]) without reading
    back the final state. *)
Definition terminates (fuel : nat) (c : cmd) (s : state) : bool :=
  match run fuel c s with Some _ => true | None => false end.

Lemma run_ncb_run : forall fuel n σl σg,
  terminates fuel (n_body n) (merge (frame n) σl σg) = true ->
  run_ncb n σl σg (merge (frame n) σg (run_res fuel (n_body n) (merge (frame n) σl σg))).
Proof.
  intros fuel n σl σg H. unfold run_res, terminates in *.
  destruct (run fuel (n_body n) (merge (frame n) σl σg)) as [s' |] eqn:E;
    [| discriminate].
  exists s'. split; [| reflexivity].
  eapply MS_Step; [apply S_NCB | apply run_sound with fuel; exact E].
Qed.

(** A pair that commutes unconditionally commutes under any condition. *)
Lemma sound_true_weaken : forall G φ f g,
  sound_comm_cond G CTrue f g -> sound_comm_cond G φ f g.
Proof.
  intros G φ f g H σ0 σ1 σ1' σ2 σ2' σf σg H1 H2 H3 H4 _.
  exact (H σ0 σ1 σ1' σ2 σ2' σf σg H1 H2 H3 H4 eq_refl).
Qed.

(** Proof automation for [sound_comm_cond] on loop-free bodies:
    compute the four final shared states with [exec], then compare them
    location by location, splitting on every comparison that occurs. *)
Ltac bool_hyps :=
  repeat match goal with
  | H : (_ || _)%bool = true |- _ => apply orb_true_iff in H; destruct H as [H | H]
  | H : (_ && _)%bool = true |- _ => let H' := fresh H in
                                     apply andb_true_iff in H; destruct H as [H' H]
  | H : (_ || _)%bool = false |- _ => let H' := fresh H in
                                      apply orb_false_iff in H; destruct H as [H' H]
  | H : (_ && _)%bool = false |- _ => apply andb_false_iff in H; destruct H as [H | H]
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : negb _ = false |- _ => apply negb_false_iff in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : Z.eqb _ _ = false |- _ => apply Z.eqb_neq in H
  | H : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H
  | H : Z.ltb _ _ = false |- _ => apply Z.ltb_ge in H
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : Z.leb _ _ = false |- _ => apply Z.leb_gt in H
  end.

Ltac simpl_state :=
  cbn -[Z.add Z.sub Z.mul Z.div Z.modulo Z.eqb Z.ltb Z.leb] in *;
  unfold update, merge in *;
  cbn -[Z.add Z.sub Z.mul Z.div Z.modulo Z.eqb Z.ltb Z.leb] in *.

(** Split on an innermost comparison (one whose operands contain no
    conditional), so that no comparison is left behind in a hypothesis. *)
Ltac no_if t := lazymatch t with context [if _ then _ else _] => fail | _ => idtac end.

Ltac split_cmp :=
  match goal with
  | |- context [Z.eqb ?a ?b] => no_if a; no_if b; destruct (Z.eqb_spec a b)
  | |- context [Z.ltb ?a ?b] => no_if a; no_if b; destruct (Z.ltb_spec a b)
  | |- context [Z.leb ?a ?b] => no_if a; no_if b; destruct (Z.leb_spec a b)
  end.

(** Squares are non-negative (for x*x in Ex. motivation). *)
Ltac add_squares :=
  repeat match goal with
  | |- context [?c * ?c] =>
      lazymatch goal with
      | _ : 0 <= c * c |- _ => fail
      | _ => assert (0 <= c * c) by nia
      end
  | _ : context [?c * ?c] |- _ =>
      lazymatch goal with
      | _ : 0 <= c * c |- _ => fail
      | _ => assert (0 <= c * c) by nia
      end
  end.

(** Rewrite with equations between integer terms (e.g. i_f = i_g after
    a split), so that equal array indices become syntactically equal. *)
Ltac rewrite_eqs :=
  repeat match goal with
  | H : @eq Z ?a ?b |- _ => progress (rewrite H in *)
  end.

Ltac finish_arith :=
  try reflexivity; rewrite_eqs; try reflexivity; try congruence; add_squares;
  first [ lia | nia | (Z.div_mod_to_equations; nia) ].

Ltac solve_comm :=
  let R1 := fresh "R" in let R2 := fresh "R" in
  let R3 := fresh "R" in let R4 := fresh "R" in
  let Hphi := fresh "Hphi" in let l := fresh "l" in let Hl := fresh "Hl" in
  intros ? ? ? ? ? ? ? R1 R2 R3 R4 Hphi;
  apply run_ncb_lf in R1; [| reflexivity];
  apply run_ncb_lf in R2; [| reflexivity];
  apply run_ncb_lf in R3; [| reflexivity];
  apply run_ncb_lf in R4; [| reflexivity];
  subst;
  intros l Hl; unfold globals in Hl; apply memb_In in Hl;
  destruct l as [? | ? ?]; cbn [base In] in Hl;
  repeat (destruct Hl as [Hl | Hl]; [subst |]); try contradiction;
  simpl_state; bool_hyps; subst;
  repeat (split_cmp; simpl_state; subst);
  finish_arith.

Ltac solve_entry :=
  split; [apply wf_pairb_sound; reflexivity |];
  split; [apply cond_okb_sound; reflexivity |];
  solve_comm.

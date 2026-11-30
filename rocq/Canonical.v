(** Canonical.v — From a Linearization to Program Order (Part C)

    [linearization] (Part B) gives an order L in which running the jobs
    one at a time produces the execution's final state: the order in which
    the jobs took their first local step.  Here we show that running them
    in program order instead gives the same state, provided that at each
    job p's first local step:

    (A1) every job y that precedes p in program order but runs later is
         independent of p, or p overtook it and p's condition for y holds;
    (A2) the jobs of p's closure (the jobs it overtook, and what they still
         wait for) that run later are pairwise unordered; and
    (A3) a job m that runs later, outside the closure, and precedes a
         closure job y in program order, is independent of y.

    SC_Local re-checks (A1) and (A2) at the first step; (A3) and the
    "independent" cases of (A1) follow from the soundness of the dependence
    analysis.  The proof sorts L by inserting each job behind the jobs that
    precede it in program order, which generalizes [overtake]: independent
    jobs commute in every state and do not change the conditions of the
    jobs they are independent of, and stability keeps the remaining
    conditions true. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Sorting.Permutation.
From Stdlib Require Import Sorting.Sorted.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Jobs.
Require Import Linearization.
Require Import Stability.
Require Import Overtake.

Open Scope list_scope.

Section Sorting.

(* ================================================================= *)
(** * 1. Assumptions *)
(* ================================================================= *)

(** The proof is generic in what a state is and how a list of jobs runs:
    [runs_seq] on shared states, or (SpawnExec) runs that also record what
    each job spawns.  [runs l s s'] must be a deterministic run of [l]
    one job at a time. *)
Context {S : Type}.
Variable runs : list job -> S -> S -> Prop.
Hypothesis runs_det : forall l s s1 s2, runs l s s1 -> runs l s s2 -> s1 = s2.
Hypothesis runs_nil : forall s s', runs [] s s' <-> s = s'.
Hypothesis runs_app : forall l1 l2 s s2,
  runs (l1 ++ l2) s s2 <-> exists s1, runs l1 s s1 /\ runs l2 s1 s2.

Let runs_cons : forall j l s s2, runs (j :: l) s s2 <-> exists s1, runs [j] s s1 /\ runs l s1 s2.
Proof. intros. apply (runs_app [j]). Qed.

(** [U]: the jobs of the execution.  [before a b]: a precedes b in program
    order.  [indep a b]: the dependence analysis relates neither job to the
    other.  [cond b a s]: b's condition for a holds in shared state s ("b
    may run before a"). *)
Variable U : list job.
Variable before : job -> job -> Prop.
Variable indep : job -> job -> Prop.
Variable cond : job -> job -> S -> Prop.

Definition unord (a b : job) (s : S) : Prop :=
  indep a b \/ (cond a b s /\ cond b a s).

Hypothesis indep_sym : forall a b, indep a b -> indep b a.

(** Soundness of the dependence analysis: independent jobs commute in
    every state, and running one does not change any condition of a job
    it is independent of (a condition's shared reads count as reads of
    both jobs). *)
Hypothesis Hcomm_indep : forall a b s s1 s2, In a U -> In b U ->
  indep a b -> runs [a; b] s s1 -> runs [b; a] s s2 -> s1 = s2.

Hypothesis Hpres_indep : forall x a c s s', In x U -> In a U -> In c U ->
  indep x a -> runs [x] s s' ->
  (cond a c s -> cond a c s') /\ (cond c a s -> cond c a s').

(** Def. Valid, and stability (Def. stable). *)
Hypothesis Hcomm_cond : forall b a s s1 s2, In a U -> In b U ->
  cond b a s -> runs [b; a] s s1 -> runs [a; b] s s2 -> s1 = s2.

Hypothesis Hstab : forall x a b s s', In x U -> In a U -> In b U ->
  cond a x s -> cond b x s -> cond b a s -> runs [x] s s' -> cond b a s'.

Hypothesis Htot : forall j s, In j U -> exists s', runs [j] s s'.

(* ================================================================= *)
(** * 2. A Job Overtaking Jobs that Precede It *)
(* ================================================================= *)

(** Running one job keeps two jobs unordered, if it is independent of one
    of them, or unordered with both. *)
Lemma unord_pres : forall m y y' s s', In m U -> In y U -> In y' U ->
  unord y y' s ->
  (indep m y \/ indep m y' \/ (unord m y s /\ unord m y' s)) ->
  runs [m] s s' -> unord y y' s'.
Proof.
  intros m y y' s s' Hm Hy Hy' [Hi | [C1 C2]] Hcase R; [left; exact Hi | right].
  destruct Hcase as [Hi | [Hi | [[Hi | [Cmy Cym]] [Hi' | [Cmy' Cy'm]]]]].
  - split; [exact (proj1 (Hpres_indep m y y' s s' Hm Hy Hy' Hi R) C1) |].
    exact (proj2 (Hpres_indep m y y' s s' Hm Hy Hy' Hi R) C2).
  - split; [exact (proj2 (Hpres_indep m y' y s s' Hm Hy' Hy Hi R) C1) |].
    exact (proj1 (Hpres_indep m y' y s s' Hm Hy' Hy Hi R) C2).
  - split; [exact (proj1 (Hpres_indep m y y' s s' Hm Hy Hy' Hi R) C1) |].
    exact (proj2 (Hpres_indep m y y' s s' Hm Hy Hy' Hi R) C2).
  - split; [exact (proj1 (Hpres_indep m y y' s s' Hm Hy Hy' Hi R) C1) |].
    exact (proj2 (Hpres_indep m y y' s s' Hm Hy Hy' Hi R) C2).
  - split; [exact (proj2 (Hpres_indep m y' y s s' Hm Hy' Hy Hi' R) C1) |].
    exact (proj1 (Hpres_indep m y' y s s' Hm Hy' Hy Hi' R) C2).
  - split.
    + exact (Hstab m y' y s s' Hm Hy' Hy Cy'm Cym C1 R).
    + exact (Hstab m y y' s s' Hm Hy Hy' Cym Cy'm C2 R).
Qed.

(** [w] runs, from s, before the jobs [os], which precede it in program
    order and are listed in program order.  [Ov]: the jobs w overtook;
    [Cl]: its closure. *)
Lemma g_overtake : forall os w s (Ov Cl : job -> Prop) s1 s2,
  incl (w :: os) U -> StronglySorted before os -> NoDup os ->
  (forall y, Ov y -> Cl y) ->
  (forall y, In y os -> indep w y \/ (Ov y /\ cond w y s)) ->
  (forall y y', In y os -> In y' os -> y <> y' -> Cl y -> Cl y' -> unord y y' s) ->
  (forall m y, In m os -> In y os -> before m y -> Cl y -> Cl m \/ indep m y) ->
  runs (w :: os) s s1 -> runs (os ++ [w]) s s2 -> s1 = s2.
Proof.
  induction os as [| m os IH]; intros w s Ov Cl s1 s2 Hin Hsort Hnd HOC HA1 HA2 HA3 R1 R2.
  - exact (runs_det _ _ _ _ R1 R2).
  - assert (Hw : In w U) by (apply Hin; left; reflexivity).
    assert (Hm : In m U) by (apply Hin; right; left; reflexivity).
    assert (Hos : forall y, In y os -> In y U) by (intros y Hy; apply Hin; right; right; exact Hy).
    apply StronglySorted_inv in Hsort as [Hsort Hmb]. rewrite Forall_forall in Hmb.
    apply NoDup_cons_iff in Hnd as [Hmn Hnd].
    (* swap w and m *)
    apply (runs_app [w; m]) in R1 as [t [Rwm Rrest]].
    destruct (Htot m s Hm) as [so Ro].
    destruct (Htot w so Hw) as [u Rw].
    assert (Rmw : runs [m; w] s u)
      by (apply (runs_app [m] [w]); exists so; split; assumption).
    assert (Ht : t = u).
    { destruct (HA1 m (or_introl eq_refl)) as [Hi | [_ Hc]].
      - exact (Hcomm_indep w m s t u Hw Hm Hi Rwm Rmw).
      - exact (Hcomm_cond w m s t u Hm Hw Hc Rwm Rmw). }
    subst u.
    apply runs_cons in R2 as [so' [Ro' R2]].
    rewrite (runs_det _ _ _ _ Ro' Ro) in R2.
    apply (IH w so Ov Cl s1 s2); auto.
    + intros y [<- | Hy]; [exact Hw | exact (Hos y Hy)].
    + (* (A1) in the state after m *)
      intros y Hy. assert (HyU := Hos y Hy).
      destruct (HA1 y (or_intror Hy)) as [Hi | [Ho Hc]]; [left; exact Hi | right].
      split; [exact Ho |].
      destruct (HA1 m (or_introl eq_refl)) as [Hi | [Hom Hcm]].
      * exact (proj1 (Hpres_indep m w y s so Hm Hw HyU (indep_sym _ _ Hi) Ro) Hc).
      * assert (Hne : m <> y) by (intros ->; exact (Hmn Hy)).
        destruct (HA2 m y (or_introl eq_refl) (or_intror Hy) Hne (HOC _ Hom) (HOC _ Ho))
          as [Hi | [Cmy Cym]].
        -- exact (proj2 (Hpres_indep m y w s so Hm HyU Hw Hi Ro) Hc).
        -- exact (Hstab m y w s so Hm HyU Hw Cym Hcm Hc Ro).
    + (* (A2) in the state after m *)
      intros y y' Hy Hy' Hne Cy Cy'.
      apply (unord_pres m y y' s so Hm (Hos y Hy) (Hos y' Hy')); [| | exact Ro].
      * exact (HA2 y y' (or_intror Hy) (or_intror Hy') Hne Cy Cy').
      * destruct (HA3 m y (or_introl eq_refl) (or_intror Hy) (Hmb y Hy) Cy) as [Cm | Hi];
          [| left; exact Hi].
        right; right. split.
        -- apply HA2; auto; [left; reflexivity | right; exact Hy | intros ->; exact (Hmn Hy)].
        -- apply HA2; auto; [left; reflexivity | right; exact Hy' | intros ->; exact (Hmn Hy')].
    + intros m' y Hm' Hy. apply HA3; right; assumption.
    + exact (proj2 (runs_cons _ _ _ _) (ex_intro _ t (conj Rw Rrest))).
Qed.

(** A condition that no state can falsify once it holds. *)
Definition fixedc (w y : job) : Prop := forall s s', cond w y s -> cond w y s'.

(** [w] runs before the jobs [os] when it is independent of each, or its
    condition for each holds and cannot change.  Then nothing else is
    needed: as each job of [os] runs, [w]'s conditions for the others
    stay true. *)
Lemma g_overtake_fixed : forall os w s s1 s2,
  incl (w :: os) U ->
  (forall y, In y os -> indep w y \/ (cond w y s /\ fixedc w y)) ->
  runs (w :: os) s s1 -> runs (os ++ [w]) s s2 -> s1 = s2.
Proof.
  induction os as [| m os IH]; intros w s s1 s2 Hin HA R1 R2.
  - exact (runs_det _ _ _ _ R1 R2).
  - assert (Hw : In w U) by (apply Hin; left; reflexivity).
    assert (Hm : In m U) by (apply Hin; right; left; reflexivity).
    apply (runs_app [w; m]) in R1 as [t [Rwm Rrest]].
    destruct (Htot m s Hm) as [so Ro].
    destruct (Htot w so Hw) as [u Rw].
    assert (Rmw : runs [m; w] s u)
      by (apply (runs_app [m] [w]); exists so; split; assumption).
    assert (Ht : t = u).
    { destruct (HA m (or_introl eq_refl)) as [Hi | [Hc _]].
      - exact (Hcomm_indep w m s t u Hw Hm Hi Rwm Rmw).
      - exact (Hcomm_cond w m s t u Hm Hw Hc Rwm Rmw). }
    subst u.
    apply runs_cons in R2 as [so' [Ro' R2]].
    rewrite (runs_det _ _ _ _ Ro' Ro) in R2.
    apply (IH w so s1 s2).
    + intros y [<- | Hy]; [exact Hw | apply Hin; right; right; exact Hy].
    + intros y Hy. destruct (HA y (or_intror Hy)) as [Hi | [Hc Hf]];
        [left; exact Hi | right; split; [exact (Hf s so Hc) | exact Hf]].
    + exact (proj2 (runs_cons _ _ _ _) (ex_intro _ t (conj Rw Rrest))).
    + exact R2.
Qed.

(* ================================================================= *)
(** * 3. Sorting into Program Order *)
(* ================================================================= *)

(** The facts at a job p's first local step, in shared state s, about the
    jobs M that run after it: each job of M that precedes p is
    independent of p or has a condition with p that holds and cannot
    change; or the facts of [g_overtake]. *)
Definition facts_at (p : job) (M : list job) (s : S) : Prop :=
  (forall y, In y M -> before y p -> indep p y \/ (cond p y s /\ fixedc p y)) \/
  exists Ov Cl : job -> Prop,
    (forall y, Ov y -> Cl y) /\
    (forall y, In y M -> before y p -> indep p y \/ (Ov y /\ cond p y s)) /\
    (forall y y', In y M -> In y' M -> before y p -> before y' p -> y <> y' ->
                  Cl y -> Cl y' -> unord y y' s) /\
    (forall m y, In m M -> In y M -> before m p -> before y p -> before m y ->
                 Cl y -> Cl m \/ indep m y).

(** The facts hold at every job of the order L, each in the state where
    it runs. *)
Inductive facts_r : list job -> S -> Prop :=
  | facts_nil : forall s, facts_r [] s
  | facts_cons : forall p M s, facts_at p M s ->
      (forall s', runs [p] s s' -> facts_r M s') -> facts_r (p :: M) s.

Lemma SS_app_inv : forall (R : job -> job -> Prop) l1 l2, StronglySorted R (l1 ++ l2) ->
  StronglySorted R l1 /\ StronglySorted R l2 /\ (forall x y, In x l1 -> In y l2 -> R x y).
Proof.
  induction l1 as [| a l1 IH]; intros l2 H; simpl in *.
  - split; [constructor | split; [exact H | intros x y []]].
  - apply StronglySorted_inv in H as [H Ha]. destruct (IH l2 H) as [H1 [H2 H3]].
    rewrite Forall_forall in Ha. split; [constructor; [exact H1 |] | split; [exact H2 |]].
    + apply Forall_forall. intros x Hx. apply Ha. apply in_or_app. left. exact Hx.
    + intros x y [<- | Hx] Hy; [apply Ha; apply in_or_app; right; exact Hy | exact (H3 x y Hx Hy)].
Qed.

Lemma SS_app : forall (R : job -> job -> Prop) l1 l2, StronglySorted R l1 -> StronglySorted R l2 ->
  (forall x y, In x l1 -> In y l2 -> R x y) -> StronglySorted R (l1 ++ l2).
Proof.
  induction l1 as [| a l1 IH]; intros l2 H1 H2 H3; simpl; [exact H2 |].
  apply StronglySorted_inv in H1 as [H1 Ha]. constructor.
  - apply IH; auto. intros x y Hx Hy. apply H3; [right |]; assumption.
  - apply Forall_forall. intros x Hx. apply in_app_or in Hx as [Hx | Hx].
    + rewrite Forall_forall in Ha. apply Ha. exact Hx.
    + apply H3; [left; reflexivity | exact Hx].
Qed.

(** Running the jobs in the order L, and in any program-order arrangement
    of them, ends in the same state. *)
Theorem sort_correct_r : forall L s s1 can s2,
  incl L U -> NoDup L -> facts_r L s -> runs L s s1 ->
  Permutation L can -> StronglySorted before can -> runs can s s2 -> s1 = s2.
Proof.
  induction L as [| p M IH]; intros s s1 can s2 Hin Hnd Hf R1 Hp Hs R2.
  - apply Permutation_nil in Hp. subst.
    apply runs_nil in R1, R2. congruence.
  - assert (Hpc : In p can) by (apply (Permutation_in _ Hp); left; reflexivity).
    apply in_split in Hpc as [A [B ->]].
    destruct (SS_app_inv _ _ _ Hs) as [SA [SpB HAp]].
    apply StronglySorted_inv in SpB as [SB HpB].
    assert (SAB : StronglySorted before (A ++ B)).
    { apply SS_app; auto. intros x y Hx Hy. exact (HAp x y Hx (or_intror Hy)). }
    assert (PAB : Permutation M (A ++ B)) by exact (Permutation_app_inv [] M A B p Hp).
    assert (Hnd' : NoDup (A ++ p :: B)) by exact (Permutation_NoDup Hp Hnd).
    apply NoDup_remove in Hnd' as [HndAB _].
    inversion Hf as [| ? ? ? Hfa Hfm]; subst.
    apply runs_cons in R1 as [sp [Rp RM]].
    assert (HMU : incl M U) by (intros y Hy; apply Hin; right; exact Hy).
    assert (HABU : incl (A ++ B) U) by (intros y Hy; apply HMU; apply (Permutation_in _ (Permutation_sym PAB)); exact Hy).
    (* run A ++ B after p *)
    assert (Htot_l : forall l t, incl l U -> exists t', runs l t t').
    { induction l as [| j l IHl]; intros t Hl; [exists t; apply runs_nil; reflexivity |].
      destruct (Htot j t (Hl j (or_introl eq_refl))) as [t1 R].
      destruct (IHl t1 (fun y Hy => Hl y (or_intror Hy))) as [t2 R'].
      exists t2. apply runs_cons. exists t1. split; assumption. }
    destruct (Htot_l (A ++ B) sp HABU) as [t RAB].
    assert (Ht : s1 = t).
    { apply (IH sp s1 (A ++ B) t HMU); auto.
      apply NoDup_cons_iff in Hnd. exact (proj2 Hnd). }
    subst t.
    apply runs_app in RAB as [u [RA RB]].
    assert (R2' : runs ((A ++ [p]) ++ B) s s2) by (rewrite <- app_assoc; exact R2).
    apply runs_app in R2' as [u' [RAp RB']].
    assert (Hpu : runs (p :: A) s u)
      by (apply runs_cons; exists sp; split; assumption).
    assert (Hu : u = u').
    { assert (HAM : forall y, In y A -> In y M)
        by (intros y Hy; apply (Permutation_in _ (Permutation_sym PAB)); apply in_or_app; left; exact Hy).
      assert (HAb : forall y, In y A -> before y p) by (intros y Hy; apply HAp; [exact Hy | left; reflexivity]).
      destruct Hfa as [HF | [Ov [Cl [HOC [HA1 [HA2 HA3]]]]]].
      { refine (g_overtake_fixed A p s u u' _ _ Hpu RAp).
        - intros y [<- | Hy]; [apply Hin; left; reflexivity | apply HMU; apply HAM; exact Hy].
        - intros y Hy. exact (HF y (HAM y Hy) (HAb y Hy)). }
      refine (g_overtake A p s Ov Cl u u' _ SA _ HOC _ _ _ Hpu RAp).
      - intros y [<- | Hy]; [apply Hin; left; reflexivity | apply HMU; apply HAM; exact Hy].
      - apply NoDup_app_remove_r in HndAB. exact HndAB.
      - intros y Hy. apply HA1; [apply HAM; exact Hy | apply HAb; exact Hy].
      - intros y y' Hy Hy' Hne Cy Cy'. apply HA2; auto.
      - intros m y Hm Hy Hmy Cy. apply HA3; auto. }
    subst u'. exact (runs_det _ _ _ _ RB RB').
Qed.

End Sorting.

Lemma runs_seq_nil : forall s s', runs_seq [] s s' <-> s = s'.
Proof. intros s s'. split; [intros H; inversion H; reflexivity | intros ->; constructor]. Qed.

(** On shared states. *)
Notation facts := (facts_r runs_seq).
Definition sort_correct := sort_correct_r runs_seq runs_seq_det runs_seq_nil runs_seq_app.

(** The facts carry over to a finer state [S] whose runs and conditions
    are seen through a map [proj] to a coarser one. *)
Lemma facts_lift : forall (S S' : Type) (proj : S -> S')
    (runs : list job -> S -> S -> Prop) (runs' : list job -> S' -> S' -> Prop)
    before indep (cond : job -> job -> S -> Prop) (cond' : job -> job -> S' -> Prop),
  (forall b a s, cond b a s <-> cond' b a (proj s)) ->
  (forall l s s', runs l s s' -> runs' l (proj s) (proj s')) ->
  forall L s, facts_r runs' before indep cond' L (proj s) -> facts_r runs before indep cond L s.
Proof.
  intros S S' proj runs runs' before indep cond cond' Hc Hr L.
  induction L as [| p M IH]; intros s H; [constructor |].
  inversion H as [| ? ? ? Ha Hm]; subst. constructor.
  - unfold facts_at, unord, fixedc in *.
    destruct Ha as [Ha | [Ov [Cl [HOC [HA1 [HA2 HA3]]]]]]; [left | right].
    + intros y Hy Hb. destruct (Ha y Hy Hb) as [Hi | [C F]]; [left; exact Hi | right].
      split; [apply Hc; exact C |].
      intros s1 s2 C1. apply Hc. apply (F (proj s1)). apply Hc. exact C1.
    + exists Ov, Cl. split; [exact HOC |]. split; [| split].
      * intros y Hy Hb. destruct (HA1 y Hy Hb) as [Hi | [O C]]; [left; exact Hi | right].
        split; [exact O | apply Hc; exact C].
      * intros y y' Hy Hy' Hb Hb' Hne Cy Cy'.
        destruct (HA2 y y' Hy Hy' Hb Hb' Hne Cy Cy') as [Hi | [C1 C2]]; [left; exact Hi | right].
        split; apply Hc; assumption.
      * exact HA3.
  - intros s' R. apply IH. apply Hm. apply Hr. exact R.
Qed.

(** Interleave.v -- Replacing (S): Jobs That Run Alongside Each Other

    [first_action_run] (SpawnOrder.v) runs the recorded jobs one at a
    time, in the order of their first actions, and needs the actions of
    each job to be contiguous ([contiguous_f]).  Here jobs may run
    alongside each other, except a job and a job it overtook
    ([over_atomic], what lock synthesis must provide).

    Running the jobs one at a time in first-action order ends in the
    trace's final state and records each job's forks, in order
    ([interleave_inv]).  Along the trace, keep for each job that has acted
    its run so far ([prun]), chained in first-action order ([pruns]); the
    chain ends in the current shared state.  When a job x acts again,
    every job after it in the chain started while x ran, so it is
    independent of x, with a disjoint footprint, or a descendant of x,
    which (A1) keeps apart from what x runs after forking; x's action
    moves to the left past their runs ([act_past_list]).

    A job that starts while another runs is independent of it or its
    descendant: otherwise the wait sets ([waits_running],
    [waits_complete]) make one overtake the other, which [over_atomic]
    excludes.  The facts that the sorting proof needs at each job carry
    over to the state where it runs in that order: that state is the
    state at its first action followed by what the jobs still running
    there do later ([complete_chain]), and the re-check at its first step
    requires those jobs to write nothing its conditions read ([quiet],
    Jobs.v). *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Sorting.Permutation.
From Stdlib Require Import Sorting.Sorted.
From Stdlib Require Import Lia.
From Stdlib Require Import Logic.FunctionalExtensionality.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Jobs.
Require Import Linearization.
Require Import Stability.
Require Import Overtake.
Require Import Canonical.
Require Import ProgramOrder.
Require Import Sequential.
Require Import Inline.
Require Import Footprint.
Require Import Spawns.
Require Import SpawnOrder.
Require Import SpawnExec.
Require Import WaitsComplete.
Require Import Spawners.

Open Scope list_scope.

(* ================================================================= *)
(** * 1. One Action of a Job *)
(* ================================================================= *)

(** Two records of a job that act alike: they differ at most in the
    local state outside the frame, which is never read. *)
Definition jeq (k k' : job) : Prop :=
  j_jid k = j_jid k' /\ j_tid k = j_tid k' /\ j_frame k = j_frame k' /\ j_body k = j_body k' /\
  forall l, memb (base l) (j_frame k) = true -> j_lstate k l = j_lstate k' l.

Lemma jeq_refl : forall k, jeq k k.
Proof. intros k. repeat split; reflexivity. Qed.

Lemma jeq_sym : forall k k', jeq k k' -> jeq k' k.
Proof.
  intros k k' [E1 [E2 [E3 [E4 E5]]]]. repeat split; try congruence.
  intros l Hl. rewrite <- E3 in Hl. symmetry. exact (E5 l Hl).
Qed.

Lemma jeq_trans : forall a b c, jeq a b -> jeq b c -> jeq a c.
Proof.
  intros a b c [A1 [A2 [A3 [A4 A5]]]] [B1 [B2 [B3 [B4 B5]]]]. repeat split; try congruence.
  intros l Hl. rewrite (A5 l Hl). apply B5. rewrite <- A3. exact Hl.
Qed.

Lemma jeq_merge : forall k k' g, jeq k k' ->
  merge (j_frame k) (j_lstate k) g = merge (j_frame k') (j_lstate k') g.
Proof.
  intros k k' g [_ [_ [Ef [_ El]]]]. extensionality v. unfold merge. rewrite <- Ef.
  destruct (memb (base v) (j_frame k)) eqn:E; [exact (El v E) | reflexivity].
Qed.

Definition setbl (k : job) (b : cmd) (s : state) : job :=
  {| j_jid := j_jid k; j_tid := j_tid k; j_frame := j_frame k; j_lstate := s; j_body := b |}.

Section Act.
Variable T : task_list.

(** One action of job k in shared state g: a local step ([SC_Local]) or
    a fork ([SC_ForkTask]), with the job it spawns (id 0). *)
Inductive act : job -> state -> job -> state -> list job -> Prop :=
  | A_Loc : forall k g b' s',
      ⟨ j_body k , merge (j_frame k) (j_lstate k) g ⟩ ↝ ⟨ b' , s' ⟩ ->
      act k g (setbl k b' s') (merge (j_frame k) g s') []
  | A_Fork : forall k g tid args rest t,
      head_newjob (j_body k) = Some (tid, args, rest) -> find_task T tid = Some t ->
      act k g (after_fork k rest) g [mk_child 0%nat t args (merge (j_frame k) (j_lstate k) g)].

(** A run of k, from its record at one point to its record at a later one. *)
Inductive prun : job -> state -> job -> state -> list job -> Prop :=
  | PR_Refl : forall k g, prun k g k g []
  | PR_Step : forall k g k1 g1 o k' g' K,
      act k g k1 g1 o -> prun k1 g1 k' g' K -> prun k g k' g' (o ++ K).

Lemma act_shape : forall k g k' g' o, act k g k' g' o ->
  j_jid k' = j_jid k /\ j_tid k' = j_tid k /\ j_frame k' = j_frame k /\
  incl (cbases (j_body k')) (cbases (j_body k)) /\ incl (writes (j_body k')) (writes (j_body k)).
Proof.
  intros k g k' g' o H. destruct H as [k g b' s' Hs | k g tid args rest t Hh Ht]; simpl.
  - repeat split; [eapply step_bases | eapply step_writes_incl]; exact Hs.
  - repeat split; [exact (proj1 (head_shape _ _ _ _ Hh)) | exact (head_writes _ _ _ _ Hh)].
Qed.

Lemma outside_incl : forall D xs ys, incl xs ys -> incl (outside D xs) (outside D ys).
Proof.
  intros D xs ys H x Hx. apply outside_In in Hx as [H1 H2]. apply outside_In. split; [exact (H x H1) | exact H2].
Qed.

Lemma act_fp : forall k g k' g' o, act k g k' g' o -> incl (shfp k') (shfp k) /\ incl (shwr k') (shwr k).
Proof.
  intros k g k' g' o H. destruct (act_shape _ _ _ _ _ H) as [_ [_ [Ef [Eb Ew]]]].
  unfold shfp, shwr. rewrite Ef. split; apply outside_incl; assumption.
Qed.

Lemma prun_shape : forall k g k' g' K, prun k g k' g' K ->
  j_jid k' = j_jid k /\ j_tid k' = j_tid k /\ j_frame k' = j_frame k /\
  incl (shfp k') (shfp k) /\ incl (shwr k') (shwr k).
Proof.
  intros k g k' g' K H. induction H as [k g | k g k1 g1 o k' g' K Ha H IH].
  - repeat split; apply incl_refl.
  - destruct (act_shape _ _ _ _ _ Ha) as [A1 [A2 [A3 _]]]. destruct (act_fp _ _ _ _ _ Ha) as [F1 F2].
    destruct IH as [B1 [B2 [B3 [B4 B5]]]]. repeat split; try congruence; eapply incl_tran; eassumption.
Qed.

(** An action changes only the shared names its job writes ... *)
Lemma act_unch : forall k g k' g' o, act k g k' g' o ->
  forall l, ~ In (base l) (shwr k) -> g' l = g l.
Proof.
  intros k g k' g' o H l Hl. destruct H as [k g b' s' Hs | k g tid args rest t Hh Ht]; [| reflexivity].
  unfold merge. destruct (memb (base l) (j_frame k)) eqn:Em; [reflexivity |].
  rewrite (step_unwritten _ _ _ _ _ Hs).
  - unfold merge. rewrite Em. reflexivity.
  - intros Hw. apply Hl. unfold shwr. apply outside_In. split; [exact Hw | apply memb_false; exact Em].
Qed.

Lemma prun_unch : forall k g k' g' K, prun k g k' g' K ->
  forall l, ~ In (base l) (shwr k) -> g' l = g l.
Proof.
  intros k g k' g' K H. induction H as [k g | k g k1 g1 o k' g' K Ha H IH]; intros l Hl; [reflexivity |].
  rewrite IH by (intros W; apply Hl; exact (proj2 (act_fp _ _ _ _ _ Ha) _ W)).
  exact (act_unch _ _ _ _ _ Ha l Hl).
Qed.

(** The merged state agrees, on the names of the job's code, for two
    shared states that agree on its footprint. *)
Lemma merge_on : forall k g h, eqon (shfp k) g h ->
  eqon (cbases (j_body k)) (merge (j_frame k) (j_lstate k) g) (merge (j_frame k) (j_lstate k) h).
Proof.
  intros k g h He l Hl. unfold merge. destruct (memb (base l) (j_frame k)) eqn:Em; [reflexivity |].
  apply He. unfold shfp. apply outside_In. split; [exact Hl | apply memb_false; exact Em].
Qed.

Lemma restrict_on : forall D s t, (forall l, In (base l) D -> s l = t l) -> restrict D s = restrict D t.
Proof.
  intros D s t H. extensionality v. unfold restrict.
  destruct (memb (base v) D) eqn:E; [apply H; apply memb_In; exact E | reflexivity].
Qed.

(** ... and depends only on the shared names it mentions. *)
Lemma act_on : forall k g k' g' o, act k g k' g' o -> forall h, eqon (shfp k) g h ->
  exists k'' h', act k h k'' h' o /\ jeq k' k'' /\ eqon (shfp k) g' h'.
Proof.
  intros k g k' g' o H. destruct H as [k g b' s' Hs | k g tid args rest t Hh Ht]; intros h He.
  - destruct (step_on _ _ _ _ Hs (cbases (j_body k)) (merge (j_frame k) (j_lstate k) h)
                (incl_refl _) (merge_on k g h He)) as [t' [Ht' Et]].
    exists (setbl k b' t'), (merge (j_frame k) h t'). split; [constructor; exact Ht' |]. split.
    + unfold setbl. repeat split; simpl; try reflexivity.
      intros l Hl. destruct (in_dec string_dec (base l) (cbases (j_body k))) as [Hc | Hc]; [exact (Et l Hc) |].
      assert (Hw : ~ In (base l) (writes (j_body k))) by (intros W; exact (Hc (writes_cbases _ _ W))).
      rewrite (step_unwritten _ _ _ _ l Hs Hw), (step_unwritten _ _ _ _ l Ht' Hw).
      unfold merge. rewrite Hl. reflexivity.
    + intros l Hl. unfold shfp in Hl. apply outside_In in Hl as [Hc Hf].
      unfold merge. apply memb_false in Hf. rewrite Hf. exact (Et l Hc).
  - exists (after_fork k rest), h. split; [| split; [apply jeq_refl | exact He]].
    replace (mk_child 0%nat t args (merge (j_frame k) (j_lstate k) g))
      with (mk_child 0%nat t args (merge (j_frame k) (j_lstate k) h)) by
      (unfold mk_child; f_equal; apply restrict_on; intros l Hl; symmetry;
       apply (merge_on k g h He); exact (proj1 (proj2 (head_shape _ _ _ _ Hh)) _ Hl)).
    exact (A_Fork k h tid args rest t Hh Ht).
Qed.

Lemma eqon_incl : forall S S' g h, incl S S' -> eqon S' g h -> eqon S g h.
Proof. intros S S' g h Hi He l Hl. exact (He l (Hi _ Hl)). Qed.

(** Records that act alike take the same action. *)
Lemma act_jeq : forall k g k' g' o, act k g k' g' o -> forall q, jeq k q ->
  exists q', act q g q' g' o /\ jeq k' q'.
Proof.
  intros k g k' g' o H q Hq. pose proof (jeq_merge k q g Hq) as Em.
  destruct Hq as [E1 [E2 [E3 [E4 E5]]]].
  destruct H as [k g b' s' Hs | k g tid args rest t Hh Ht].
  - exists (setbl q b' s'). rewrite E3. split.
    + rewrite E4, Em in Hs. constructor. exact Hs.
    + unfold setbl. repeat split; simpl; congruence.
  - exists (after_fork q rest). rewrite Em. split.
    + rewrite E4 in Hh. exact (A_Fork q g tid args rest t Hh Ht).
    + unfold after_fork. repeat split; simpl; try congruence. exact E5.
Qed.

Lemma prun_jeq : forall k g k' g' K, prun k g k' g' K -> forall q, jeq k q ->
  exists q', prun q g q' g' K /\ jeq k' q'.
Proof.
  intros k g k' g' K H. induction H as [k g | k g k1 g1 o k' g' K Ha H IH]; intros q Hq.
  - exists q. split; [constructor | exact Hq].
  - destruct (act_jeq _ _ _ _ _ Ha q Hq) as [q1 [Ha' Hq1]].
    destruct (IH q1 Hq1) as [q' [R Hq']]. exists q'. split; [econstructor; eassumption | exact Hq'].
Qed.

Lemma jeq_fp : forall k q, jeq k q -> shfp k = shfp q /\ shwr k = shwr q.
Proof. intros k q [_ [_ [E3 [E4 _]]]]. unfold shfp, shwr. rewrite E3, E4. split; reflexivity. Qed.

Lemma prun_on : forall k g k' g' K, prun k g k' g' K -> forall h, eqon (shfp k) g h ->
  exists k'' h', prun k h k'' h' K /\ jeq k' k'' /\ eqon (shfp k) g' h'.
Proof.
  intros k g k' g' K H. induction H as [k g | k g k1 g1 o k' g' K Ha H IH]; intros h He.
  - exists k, h. split; [constructor | split; [apply jeq_refl | exact He]].
  - destruct (act_on _ _ _ _ _ Ha h He) as [k1' [h1 [Ha' [Ej E1]]]].
    destruct (act_fp _ _ _ _ _ Ha) as [F1 F2].
    destruct (IH h1 (eqon_incl _ _ _ _ F1 E1)) as [k2 [h2 [R [Ej2 E2]]]].
    destruct (prun_jeq _ _ _ _ _ R k1' Ej) as [k'' [R' Ej']].
    exists k'', h2. split; [econstructor; eassumption | split; [exact (jeq_trans _ _ _ Ej2 Ej') |]].
    intros l Hl. destruct (in_dec string_dec (base l) (shwr k1)) as [Hw | Hw].
    + exact (E2 l (shwr_shfp _ _ Hw)).
    + rewrite (prun_unch _ _ _ _ _ H l Hw).
      assert (Hw' : ~ In (base l) (shwr k1')) by (rewrite <- (proj2 (jeq_fp _ _ Ej)); exact Hw).
      rewrite (prun_unch _ _ _ _ _ R' l Hw'). exact (E1 l Hl).
Qed.

Lemma prun_bases : forall k g k' g' K, prun k g k' g' K ->
  incl (cbases (j_body k')) (cbases (j_body k)) /\ incl (writes (j_body k')) (writes (j_body k)).
Proof.
  intros k g k' g' K H. induction H as [k g | k g k1 g1 o k' g' K Ha H [IH1 IH2]]; [split; apply incl_refl |].
  destruct (act_shape _ _ _ _ _ Ha) as [_ [_ [_ [B1 B2]]]]. split; eapply incl_tran; eassumption.
Qed.

(** Once it has forked, a job runs only code after its first newJob. *)
Lemma prun_after : forall k g k' g' K, prun k g k' g' K -> K <> [] ->
  incl (cbases (j_body k')) (after_rd (j_body k)) /\ incl (writes (j_body k')) (after_wr (j_body k)).
Proof.
  intros k g k' g' K H. induction H as [k g | k g k1 g1 o k' g' K Ha H IH]; intros Hne; [contradiction |].
  destruct K as [| x K].
  - destruct Ha as [k g b' s' Hs | k g tid args rest t Hh Ht]; [rewrite app_nil_r in Hne; contradiction |].
    destruct (prun_bases _ _ _ _ _ H) as [B1 B2]. destruct (head_after _ _ _ _ Hh) as [A1 A2].
    simpl in B1, B2. split; eapply incl_tran; eassumption.
  - destruct (IH ltac:(discriminate)) as [I1 I2].
    destruct Ha as [k g b' s' Hs | k g tid args rest t Hh Ht]; simpl in I1, I2.
    + destruct (step_after _ _ _ _ Hs) as [S1 S2]. split; eapply incl_tran; eassumption.
    + destruct (head_after _ _ _ _ Hh) as [A1 A2].
      split; eapply incl_tran; [exact I1 | eapply incl_tran; [apply after_rd_incl | exact A1]
                              | exact I2 | eapply incl_tran; [apply after_wr_incl | exact A2]].
Qed.

(** A run followed by one more action. *)
Lemma prun_snoc : forall k g k1 g1 K k2 g2 o, prun k g k1 g1 K -> act k1 g1 k2 g2 o ->
  prun k g k2 g2 (K ++ o).
Proof.
  intros k g k1 g1 K k2 g2 o H. induction H as [k g | k g k0 g0 o0 k' g' K Ha H IH]; intros A.
  - replace ([] ++ o) with (o ++ []) by (rewrite app_nil_r; reflexivity). econstructor; [exact A | constructor].
  - rewrite <- app_assoc. econstructor; [exact Ha | exact (IH A)].
Qed.

(* ================================================================= *)
(** * 2. An Action Moves Left Past a Disjoint Run *)
(* ================================================================= *)

(** x acts after a run of y; their footprints, within those of [x0] and
    [y0], are disjoint.  Then x can act first, and y's run follows, to the
    same state. *)
Lemma act_past : forall x0 y0 x y g1 y' g2 Ky x' g3 o,
  disjoint_fp x0 y0 -> incl (shfp x) (shfp x0) -> incl (shwr x) (shwr x0) ->
  incl (shfp y) (shfp y0) -> incl (shwr y) (shwr y0) ->
  prun y g1 y' g2 Ky -> act x g2 x' g3 o ->
  exists x'' g1' y'', act x g1 x'' g1' o /\ jeq x' x'' /\ prun y g1' y'' g3 Ky /\ jeq y' y''.
Proof.
  intros x0 y0 x y g1 y' g2 Ky x' g3 o [D1 D2] Hx Hxw Hy Hyw R A.
  assert (Wx : forall v, In v (shwr x) -> ~ In v (shfp y)) by (intros v W F; exact (D1 v (Hxw _ W) (Hy _ F))).
  assert (Wy : forall v, In v (shwr y) -> ~ In v (shfp x)) by (intros v W F; exact (D2 v (Hyw _ W) (Hx _ F))).
  assert (E1 : eqon (shfp x) g2 g1).
  { intros l Hl. apply (prun_unch _ _ _ _ _ R l). intros W. exact (Wy _ W Hl). }
  destruct (act_on _ _ _ _ _ A g1 E1) as [x'' [g1' [A' [Ex E2]]]].
  assert (E3 : eqon (shfp y) g1 g1').
  { intros l Hl. symmetry. apply (act_unch _ _ _ _ _ A' l). intros W. exact (Wx _ W Hl). }
  destruct (prun_on _ _ _ _ _ R g1' E3) as [y'' [g4 [R' [Ey E4]]]].
  exists x'', g1', y''. split; [exact A' | split; [exact Ex | split; [| exact Ey]]].
  replace g3 with g4; [exact R' |].
  extensionality l.
  destruct (in_dec string_dec (base l) (shwr y)) as [Iy | Iy].
  - rewrite <- (E4 l (shwr_shfp _ _ Iy)).
    symmetry. apply (act_unch _ _ _ _ _ A l). intros W. exact (Wy _ Iy (shwr_shfp _ _ W)).
  - rewrite (prun_unch _ _ _ _ _ R' l Iy).
    destruct (in_dec string_dec (base l) (shwr x)) as [Ix | Ix].
    + symmetry. exact (E2 l (shwr_shfp _ _ Ix)).
    + rewrite (act_unch _ _ _ _ _ A' l Ix), (act_unch _ _ _ _ _ A l Ix).
      symmetry. exact (prun_unch _ _ _ _ _ R l Iy).
Qed.
(** The runs of several jobs, one after the other: (record at first
    action, current record), each run tagged with its job's id. *)
Inductive pruns : list (job * job) -> state -> state -> list (job_id * job) -> Prop :=
  | PS_Nil : forall g, pruns [] g g []
  | PS_Cons : forall p q rest g g1 g2 K K',
      prun p g q g1 K -> pruns rest g1 g2 K' ->
      pruns ((p, q) :: rest) g g2 (map (fun c => (j_jid p, c)) K ++ K').

Definition peq (a b : job * job) : Prop := fst a = fst b /\ jeq (snd a) (snd b).

(** An action moves left past the runs of jobs disjoint from it. *)
Lemma act_past_list : forall Q g1 g2 KQ, pruns Q g1 g2 KQ ->
  forall x0 x x' g3 o, act x g2 x' g3 o -> incl (shfp x) (shfp x0) -> incl (shwr x) (shwr x0) ->
  (forall p q, In (p, q) Q -> disjoint_fp x0 p) ->
  exists x'' g1' Q', act x g1 x'' g1' o /\ jeq x' x'' /\ pruns Q' g1' g3 KQ /\ Forall2 peq Q Q'.
Proof.
  intros Q g1 g2 KQ H. induction H as [g | p q rest g g1 g2 K K' R H IH];
    intros x0 x x' g3 o A Hx Hxw HD.
  - exists x', g3, []. split; [exact A | split; [apply jeq_refl | split; [constructor | constructor]]].
  - destruct (IH x0 x x' g3 o A Hx Hxw (fun p' q' Hi => HD p' q' (or_intror Hi)))
      as [x1 [g1' [Q' [A1 [E1 [R1 F1]]]]]].
    destruct (act_past x0 p x p g q g1 K x1 g1' o (HD p q (or_introl eq_refl)) Hx Hxw
                (incl_refl _) (incl_refl _) R A1)
      as [x2 [g0' [q' [A2 [E2 [R2 Eq]]]]]].
    exists x2, g0', ((p, q') :: Q'). split; [exact A2 | split; [exact (jeq_trans _ _ _ E1 E2) | split]].
    + econstructor; [exact R2 | exact R1].
    + constructor; [split; [reflexivity | exact Eq] | exact F1].
Qed.

(** A run that has finished is the job run as one block. *)
Lemma prun_done : forall k g k' g' K, prun k g k' g' K -> j_body k' = SKIP ->
  runs_sp T [k] g g' (map (fun c => (j_jid k, c)) K).
Proof.
  intros k g k' g' K H. induction H as [k g | k g k1 g1 o k' g' K Ha H IH]; intros Hs.
  - change (map (fun c => (j_jid k, c)) []) with (map (fun c : job => (j_jid k, c)) [] ++ (@nil (job_id * job))).
    econstructor; [rewrite Hs; constructor; apply MS_Refl |]. rewrite merge_back. constructor.
  - specialize (IH Hs). destruct Ha as [k g b' s' Hst | k g tid args rest t Hh Ht].
    + simpl. exact (sp_after_step T k (setbl k b' s') g g' _ eq_refl eq_refl Hst IH).
    + simpl. exact (sp_after_fork T k rest tid args t g g' _ Hh Ht IH).
Qed.

Lemma pruns_done : forall Ch g g' K, pruns Ch g g' K ->
  (forall p q, In (p, q) Ch -> j_body q = SKIP) -> runs_sp T (map fst Ch) g g' K.
Proof.
  intros Ch g g' K H. induction H as [g | p q rest g g1 g2 K K' R H IH]; intros Hs; [constructor |].
  exact (runs_sp_app T [p] (map fst rest) _ _ _ _ _ (prun_done _ _ _ _ _ R (Hs p q (or_introl eq_refl)))
           (IH (fun p' q' Hi => Hs p' q' (or_intror Hi)))).
Qed.

Lemma pruns_app : forall Ch1 g g1 K1, pruns Ch1 g g1 K1 -> forall Ch2 g2 K2, pruns Ch2 g1 g2 K2 ->
  pruns (Ch1 ++ Ch2) g g2 (K1 ++ K2).
Proof.
  intros Ch1 g g1 K1 H. induction H as [g | p q rest g g1 g2 K K' R H IH]; intros Ch2 g3 K2 H2; [exact H2 |].
  simpl. rewrite <- app_assoc. econstructor; [exact R | exact (IH _ _ _ H2)].
Qed.

Lemma pruns_app_inv : forall Ch1 Ch2 g g2 K, pruns (Ch1 ++ Ch2) g g2 K ->
  exists g1 K1 K2, pruns Ch1 g g1 K1 /\ pruns Ch2 g1 g2 K2 /\ K = K1 ++ K2.
Proof.
  induction Ch1 as [| [p q] Ch1 IH]; intros Ch2 g g2 K H.
  - exists g, [], K. split; [constructor | split; [exact H | reflexivity]].
  - inversion H as [| ? ? ? ? g1 ? K0 K' R H' E1 E2 E3 E4]; subst.
    destruct (IH _ _ _ _ H') as [g3 [K1 [K2 [H1 [H2 ->]]]]].
    exists g3, (map (fun c => (j_jid p, c)) K0 ++ K1), K2.
    split; [econstructor; eassumption | split; [exact H2 | rewrite app_assoc; reflexivity]].
Qed.

(** The children of a chain are tagged with the ids of its jobs. *)
Lemma pruns_tags : forall Ch g g' K, pruns Ch g g' K ->
  forall x, In x K -> In (fst x) (map (fun pq => j_jid (fst pq)) Ch).
Proof.
  intros Ch g g' K H. induction H as [g | p q rest g g1 g2 K K' R H IH]; intros x Hx; [contradiction |].
  apply in_app_or in Hx as [Hx | Hx].
  - apply in_map_iff in Hx as [c [<- _]]. left. reflexivity.
  - right. exact (IH x Hx).
Qed.

(** Actions are deterministic. *)
Lemma act_det : forall k g k1 g1 o1 k2 g2 o2, act k g k1 g1 o1 -> act k g k2 g2 o2 ->
  k1 = k2 /\ g1 = g2 /\ o1 = o2.
Proof.
  intros k g k1 g1 o1 k2 g2 o2 H1 H2.
  destruct H1 as [k g b1 s1 Hs1 | k g tid1 args1 rest1 t1 Hh1 Ht1];
    inversion H2 as [k' g' b2 s2 Hs2 | k' g' tid2 args2 rest2 t2 Hh2 Ht2]; subst.
  - destruct (step_det _ _ _ _ _ _ Hs1 Hs2) as [-> ->]. auto.
  - exfalso. exact (head_newjob_stuck _ _ _ _ _ _ _ Hh2 Hs1).
  - exfalso. exact (head_newjob_stuck _ _ _ _ _ _ _ Hh1 Hs2).
  - rewrite Hh1 in Hh2. injection Hh2 as <- <- <-. rewrite Ht1 in Ht2. injection Ht2 as <-. auto.
Qed.

Lemma act_skip : forall k g k' g' o, j_body k = SKIP -> ~ act k g k' g' o.
Proof.
  intros k g k' g' o Hs H. destruct H as [k g b s' Hst | k g tid args rest t Hh Ht].
  - rewrite Hs in Hst. exact (skip_no_step _ _ _ Hst).
  - rewrite Hs in Hh. discriminate.
Qed.

(** A run that stops early is a prefix of a run to the end. *)
Lemma prun_prefix : forall k g q g1 K1, prun k g q g1 K1 ->
  forall qf gf Kf, prun k g qf gf Kf -> j_body qf = SKIP ->
  exists K2, prun q g1 qf gf K2 /\ Kf = K1 ++ K2.
Proof.
  intros k g q g1 K1 H. induction H as [k g | k g k1 g1' o k' g' K Ha H IH]; intros qf gf Kf Hf Hs.
  - exists Kf. split; [exact Hf | reflexivity].
  - inversion Hf as [k0 g0 | k0 g0 k2 g2 o2 k3 g3 K3 Ha2 Hf2]; subst.
    + exfalso. exact (act_skip _ _ _ _ _ Hs Ha).
    + destruct (act_det _ _ _ _ _ _ _ _ Ha Ha2) as [<- [<- <-]].
      destruct (IH _ _ _ Hf2 Hs) as [K2 [R E]]. exists K2. split; [exact R | rewrite E, app_assoc; reflexivity].
Qed.

Lemma prun_cat : forall k g k1 g1 K1, prun k g k1 g1 K1 -> forall k2 g2 K2, prun k1 g1 k2 g2 K2 ->
  prun k g k2 g2 (K1 ++ K2).
Proof.
  intros k g k1 g1 K1 H. induction H as [k g | k g k0 g0 o k' g' K Ha H IH]; intros k2 g2 K2 H2; [exact H2 |].
  rewrite <- app_assoc. econstructor; [exact Ha | exact (IH _ _ _ H2)].
Qed.

(** Local steps of the code are local actions. *)
Lemma multi_prun : forall c s c' s', ⟨ c , s ⟩ ↝* ⟨ c' , s' ⟩ ->
  forall k g, j_body k = c -> merge (j_frame k) (j_lstate k) g = s ->
  exists k', prun k g k' (merge (j_frame k) g s') [] /\ j_body k' = c' /\ j_frame k' = j_frame k /\
    j_jid k' = j_jid k /\ merge (j_frame k') (j_lstate k') (merge (j_frame k) g s') = s'.
Proof.
  intros c s c' s' H. induction H as [c s | c s c1 s1 c2 s2 Hs H IH]; intros k g Hb Hm.
  - exists k. rewrite <- Hm, merge_back. split; [constructor | auto].
  - assert (A : act k g (setbl k c1 s1) (merge (j_frame k) g s1) []).
    { constructor. rewrite Hb, Hm. exact Hs. }
    destruct (IH (setbl k c1 s1) (merge (j_frame k) g s1) eq_refl ltac:(simpl; apply merge_self))
      as [k' [R [Eb [Ef [Ej Em]]]]].
    simpl in R, Ef, Ej, Em. rewrite merge_shadow in R, Em.
    exists k'. split; [exact (PR_Step _ _ _ _ _ _ _ _ A R) | auto].
Qed.

(** A block run is a run of actions to the end. *)
Lemma run_body_prun : forall c s s' K, run_body T c s s' K ->
  forall k g, j_body k = c -> merge (j_frame k) (j_lstate k) g = s ->
  exists kf, prun k g kf (merge (j_frame k) g s') K /\ j_body kf = SKIP.
Proof.
  intros c s s' K H. induction H as [c s s' R | c s b' s1 tid args rest t s2 K R Hh Ht H IH]; intros k g Hb Hm.
  - destruct (multi_prun _ _ _ _ R k g Hb Hm) as [k' [P [Eb _]]]. exists k'. auto.
  - destruct (multi_prun _ _ _ _ R k g Hb Hm) as [k' [P [Eb [Ef [Ej Em]]]]].
    assert (A : act k' (merge (j_frame k) g s1) (after_fork k' rest) (merge (j_frame k) g s1)
                  [mk_child 0%nat t args s1]).
    { replace (mk_child 0%nat t args s1)
        with (mk_child 0%nat t args (merge (j_frame k') (j_lstate k') (merge (j_frame k) g s1))) by (rewrite Em; reflexivity).
      apply (A_Fork k' _ tid args rest t); [rewrite Eb; exact Hh | exact Ht]. }
    destruct (IH (after_fork k' rest) (merge (j_frame k) g s1) eq_refl ltac:(simpl; exact Em))
      as [kf [P2 Es]].
    simpl in P2. rewrite Ef, merge_shadow in P2.
    exists kf. split; [| exact Es].
    change (mk_child 0%nat t args s1 :: K) with ([] ++ [mk_child 0%nat t args s1] ++ K).
    exact (prun_cat _ _ _ _ _ P _ _ _ (PR_Step _ _ _ _ _ _ _ _ A P2)).
Qed.

Lemma runs_sp_prun : forall p g g' K, runs_sp T [p] g g' K ->
  exists pf K0, prun p g pf g' K0 /\ j_body pf = SKIP /\ K = map (fun c => (j_jid p, c)) K0.
Proof.
  intros p g g' K H. inversion H as [| ? ? ? s' Kb ? K' Rb Rn]; subst. inversion Rn; subst.
  destruct (run_body_prun _ _ _ _ Rb p g eq_refl eq_refl) as [pf [P Es]].
  exists pf, Kb. rewrite app_nil_r. auto.
Qed.

Lemma peq_in_r : forall Q Q' y, Forall2 peq Q Q' -> In y Q' -> exists x, In x Q /\ peq x y.
Proof.
  intros Q Q' y H. induction H as [| x y' Q Q' Hp H IH]; intros Hy; [contradiction |].
  destruct Hy as [<- | Hy]; [exists x; split; [left; reflexivity | exact Hp] |].
  destruct (IH Hy) as [x' [Hx Hp']]. exists x'. split; [right; exact Hx | exact Hp'].
Qed.

Lemma peq_refl_list : forall Q, Forall2 peq Q Q.
Proof. induction Q as [| x Q IH]; constructor; [split; [reflexivity | apply jeq_refl] | exact IH]. Qed.

Lemma peq_trans_list : forall Q1 Q2 Q3, Forall2 peq Q1 Q2 -> Forall2 peq Q2 Q3 -> Forall2 peq Q1 Q3.
Proof.
  intros Q1 Q2 Q3 H. revert Q3. induction H as [| x y Q1 Q2 [E1 J1] H IH]; intros Q3 H2; inversion H2 as [| ? z ? Q3' [E2 J2] H2']; subst;
    constructor; [split; [congruence | exact (jeq_trans _ _ _ J1 J2)] | exact (IH _ H2')].
Qed.

(** A run moves left past the runs of jobs disjoint from it. *)
Lemma prun_past_list : forall x g2 x' g3 Kx, prun x g2 x' g3 Kx ->
  forall x0 Q g1 KQ, pruns Q g1 g2 KQ -> incl (shfp x) (shfp x0) -> incl (shwr x) (shwr x0) ->
  (forall p q, In (p, q) Q -> disjoint_fp x0 p) ->
  exists x'' g1' Q', prun x g1 x'' g1' Kx /\ jeq x' x'' /\ pruns Q' g1' g3 KQ /\ Forall2 peq Q Q'.
Proof.
  intros x g2 x' g3 Kx H. induction H as [x g | x g x1 g21 o x' g3 K Ha H IH];
    intros x0 Q g1 KQ HQ Hx Hxw HD.
  - exists x, g1, Q. split; [constructor | split; [apply jeq_refl | split; [exact HQ | apply peq_refl_list]]].
  - destruct (act_past_list _ _ _ _ HQ x0 x x1 g21 o Ha Hx Hxw HD) as [x1' [g1a [Q1 [A1 [E1 [R1 F1]]]]]].
    destruct (act_fp _ _ _ _ _ Ha) as [Fx Fw].
    destruct (IH x0 Q1 g1a KQ R1 (incl_tran Fx Hx) (incl_tran Fw Hxw)) as [x2 [g1b [Q2 [P2 [E2 [R2 F2]]]]]].
    { intros p q Hi. destruct (peq_in_r _ _ _ F1 Hi) as [[p' q'] [Hi' [Ep _]]]. simpl in Ep. subst p'.
      exact (HD p q' Hi'). }
    destruct (prun_jeq _ _ _ _ _ P2 x1' E1) as [x3 [P3 E3]].
    exists x3, g1b, Q2. split; [econstructor; [exact A1 | exact P3] |].
    split; [exact (jeq_trans _ _ _ E2 E3) | split; [exact R2 | exact (peq_trans_list _ _ _ F1 F2)]].
Qed.

Lemma pruns_unch : forall Q a b K, pruns Q a b K ->
  forall l, (forall r, In r Q -> ~ In (base l) (shwr (fst r))) -> b l = a l.
Proof.
  intros Q a b K H. induction H as [g | p q rest g g1 g2 K K' R H IH]; intros l Hl; [reflexivity |].
  rewrite (IH l (fun r Hr => Hl r (or_intror Hr))).
  exact (prun_unch _ _ _ _ _ R l (Hl (p, q) (or_introl eq_refl))).
Qed.

(** Completing the runs of a chain: the jobs run one at a time, each to
    the end, end in the chain's state followed by what the jobs still do
    from their current records, when each job's remaining run is disjoint
    from the jobs after it. *)
Lemma complete_chain_rm : forall Ch g0 a Kc, pruns Ch g0 a Kc ->
  (forall p, In p (map fst Ch) -> forall g, exists g' K, runs_sp T [p] g g' K) ->
  (forall Ch1 p q Ch2 p2 q2 Ch3, Ch = Ch1 ++ (p, q) :: Ch2 ++ (p2, q2) :: Ch3 -> disjoint_fp p2 q) ->
  exists Rm cs Krm, pruns Rm a cs Krm /\ runs_seq (map fst Ch) g0 cs /\
    forall r, In r Rm -> exists p, In (p, fst r) Ch.
Proof.
  intros Ch. induction Ch as [| [p q] Ch IH] using rev_ind; intros g0 a Kc HR Htot HD.
  - inversion HR; subst. exists [], a, []. split; [constructor | split; [constructor | intros r []]].
  - destruct (pruns_app_inv _ _ _ _ _ HR) as [a0 [K0 [K1 [R0 [R1 EK]]]]].
    inversion R1 as [| p' q' rest g g1 g2 Kp Kn Rp Rn E1 E2 E3 E4]; subst.
    inversion Rn; subst.
    destruct (IH g0 a0 K0 R0) as [Rm0 [c0 [Krm0 [PRm0 [Rs0 Hrm0]]]]].
    { intros p0 Hp0 g. apply Htot. rewrite map_app. apply in_or_app. left. exact Hp0. }
    { intros Ch1 p1 q1 Ch2 p2 q2 Ch3 E. apply (HD Ch1 p1 q1 Ch2 p2 q2 (Ch3 ++ [(p, q)])).
      rewrite E. repeat (rewrite <- app_assoc; simpl). reflexivity. }
    destruct (Htot p ltac:(rewrite map_app; apply in_or_app; right; left; reflexivity) c0) as [cf [Kf Hf]].
    destruct (runs_sp_prun _ _ _ _ Hf) as [pf [K0' [Pf [Spf _]]]].
    destruct (prun_past_list _ _ _ _ _ Pf p Rm0 a0 Krm0 PRm0 (incl_refl _) (incl_refl _))
      as [pf' [X [Rm0' [Pf' [Ej [PRm0' F0]]]]]].
    { intros r1 r2 Hi. destruct (Hrm0 (r1, r2) Hi) as [pi Hpi]. simpl in Hpi.
      apply in_split in Hpi as [Ch1 [Ch2 ECh]].
      apply (HD Ch1 pi r1 Ch2 p q []). rewrite ECh. repeat (rewrite <- app_assoc; simpl). reflexivity. }
    assert (Spf' : j_body pf' = SKIP) by (destruct Ej as [_ [_ [_ [Eb _]]]]; congruence).
    destruct (prun_prefix _ _ _ _ _ Rp _ _ _ Pf' Spf') as [K2 [Rq _]].
    exists ((q, pf') :: Rm0'), cf, (map (fun c => (j_jid q, c)) K2 ++ Krm0).
    split; [econstructor; [exact Rq | exact PRm0'] |]. split.
    + rewrite map_app. apply runs_seq_app. exists c0. split; [exact Rs0 | exact (runs_sp_seq _ _ _ _ _ Hf)].
    + intros r [<- | Hr].
      * exists p. apply in_or_app. right. left. reflexivity.
      * destruct (peq_in_r _ _ _ F0 Hr) as [r0 [Hr0 [Er _]]]. destruct (Hrm0 r0 Hr0) as [p0 Hp0].
        exists p0. rewrite <- Er. apply in_or_app. left. exact Hp0.
Qed.

Lemma complete_chain : forall Ch g0 a Kc, pruns Ch g0 a Kc ->
  (forall p, In p (map fst Ch) -> forall g, exists g' K, runs_sp T [p] g g' K) ->
  (forall Ch1 p q Ch2 p2 q2 Ch3, Ch = Ch1 ++ (p, q) :: Ch2 ++ (p2, q2) :: Ch3 -> disjoint_fp p2 q) ->
  exists cs, runs_seq (map fst Ch) g0 cs /\
    forall l, (forall p q, In (p, q) Ch -> ~ In (base l) (shwr q)) -> cs l = a l.
Proof.
  intros Ch g0 a Kc HR Htot HD.
  destruct (complete_chain_rm Ch g0 a Kc HR Htot HD) as [Rm [cs [Krm [PRm [Rs Hrm]]]]].
  exists cs. split; [exact Rs |]. intros l Hl. apply (pruns_unch _ _ _ _ PRm l).
  intros r Hr. destruct (Hrm r Hr) as [p Hp]. exact (Hl p (fst r) Hp).
Qed.

End Act.

(* ================================================================= *)
(** * 3. Actions of the Trace *)
(* ================================================================= *)

(** Job b acts between two actions of job a. *)
Definition interleaves (es : list event) (a b : job_id) : Prop :=
  a <> b /\ exists pre mid post e1 e2 e,
    es = pre ++ e1 :: mid ++ e2 :: post /\ actor e1 = Some a /\ actor e2 = Some a /\
    In e mid /\ actor e = Some b.

(** Job b starts (acts for the first time) between two actions of job a. *)
Definition starts_within (es : list event) (a b : job_id) : Prop :=
  a <> b /\ exists pre mid post e1 e2,
    es = pre ++ e1 :: mid ++ e2 :: post /\ actor e1 = Some a /\ actor e2 = Some a /\
    ~ acts b pre /\ acts b mid.

(** (A1) for an ancestor [x] of [y]: the code [x] runs after its first
    newJob reads nothing [y] writes and writes nothing [y] mentions,
    outside [y]'s frame. *)
Definition a1_pair (x y : job) : Prop :=
  (forall v, In v (shwr y) -> ~ In v (after_rd (j_body x))) /\
  (forall v, In v (shfp y) -> ~ In v (after_wr (j_body x))).

Lemma acts_app_inv : forall a l1 l2, acts a (l1 ++ l2) -> acts a l1 \/ acts a l2.
Proof.
  intros a l1 l2 [e [He Ha]]. apply in_app_or in He as [He | He]; [left | right]; exists e; auto.
Qed.

Lemma disj_sub : forall p q y, incl (shfp q) (shfp p) -> incl (shwr q) (shwr p) ->
  disjoint_fp p y -> disjoint_fp q y.
Proof.
  intros p q y Hf Hw [D1 D2]. split.
  - intros v Hv. exact (D1 v (Hw v Hv)).
  - intros v Hv Hq. exact (D2 v Hv (Hf v Hq)).
Qed.

Lemma a1_disj : forall p q y, incl (cbases (j_body q)) (after_rd (j_body p)) ->
  incl (writes (j_body q)) (after_wr (j_body p)) -> a1_pair p y -> disjoint_fp q y.
Proof.
  intros p q y Hr Hw [A1 A2]. split.
  - intros v Hv Hy. unfold shwr in Hv. apply outside_In in Hv as [Hv _]. exact (A2 v Hy (Hw v Hv)).
  - intros v Hv Hq. unfold shfp in Hq. apply outside_In in Hq as [Hq _]. exact (A1 v Hv (Hr v Hq)).
Qed.

Lemma disjoint_fp_sym : forall a b, disjoint_fp a b -> disjoint_fp b a.
Proof. intros a b [D1 D2]. split; assumption. Qed.

Lemma skip_disj : forall p q, j_body q = SKIP -> disjoint_fp p q.
Proof.
  intros p q Hs. split; intros v Hv H'.
  - unfold shfp in H'. rewrite Hs in H'. apply outside_In in H' as [[] _].
  - unfold shwr in Hv. rewrite Hs in Hv. apply outside_In in Hv as [[] _].
Qed.

(** (A1) for the conditions: the code [x] runs after its first newJob
    writes no shared name that a condition of [y]'s task reads. *)
Definition a1_cond (spec : sched_spec) (x y : job) : Prop :=
  forall t φ, (sp_cond spec (j_tid y) t = Some φ \/ sp_cond spec t (j_tid y) = Some φ) ->
  forall v, In v (cfp φ) -> ~ In v (after_wr (j_body x)).

(** Its form on tasks: after its first newJob, task [w] writes no shared
    name that a condition of a task it can spawn reads. *)
Definition spawn_cond_ok (spec : sched_spec) (T : task_list) (w : task_id) : Prop :=
  forall tw, find_task T w = Some tw -> forall u a, Footprint.reach T w u a ->
  forall t φ, (sp_cond spec u t = Some φ \/ sp_cond spec t u = Some φ) ->
  forall v, In v (cfp φ) -> ~ In v (after_wr (t_body tw)).

Definition spawn_cond_ok_all (spec : sched_spec) (T : task_list) (w : task_id) : Prop :=
  spawn_cond_ok spec T w /\ forall u a, Footprint.reach T w u a -> spawn_cond_ok spec T u.

(** A decidable check for [spawn_cond_ok_all], over the spawn closure of
    [spawn_ok_allb]; [ts] lists the tasks with commutativity entries. *)
Definition cond_reads_ok (w : list var) (o : option cond) : bool :=
  match o with Some φ => forallb (fun v => negb (memb v w)) (cfp φ) | None => true end.

Definition cond_ok_from (spec : sched_spec) (T : task_list) (ts : list task_id) (n : nat) (x : task_id) : bool :=
  match find_task T x with
  | None => true
  | Some tx => forallb (fun p => forallb (fun t =>
                 cond_reads_ok (after_wr (t_body tx)) (sp_cond spec (fst p) t) &&
                 cond_reads_ok (after_wr (t_body tx)) (sp_cond spec t (fst p))) ts) (cert T n x)
  end.

Definition spawn_cond_ok_allb (spec : sched_spec) (T : task_list) (ts : list task_id) (n : nat) (w : task_id) : bool :=
  let D := w :: map fst (cert T n w) in
  forallb (closed T n) D && forallb (cond_ok_from spec T ts n) D.

Lemma cond_reads_ok_sound : forall w φ, cond_reads_ok w (Some φ) = true ->
  forall v, In v (cfp φ) -> ~ In v w.
Proof.
  intros w φ H v Hv. simpl in H. rewrite forallb_forall in H.
  specialize (H v Hv). rewrite negb_true_iff, memb_false in H. exact H.
Qed.

Theorem spawn_cond_ok_allb_sound : forall spec T ts n w,
  (forall u t φ, sp_cond spec u t = Some φ -> In u ts /\ In t ts) ->
  spawn_cond_ok_allb spec T ts n w = true -> spawn_cond_ok_all spec T w.
Proof.
  intros spec T ts n w Hts H. unfold spawn_cond_ok_allb in H. apply andb_true_iff in H as [Hc Ho].
  set (D := w :: map fst (cert T n w)) in *.
  assert (Ok : forall x, In x D -> spawn_cond_ok spec T x).
  { intros x Hx tx Htx u a Hr t φ Hφ v Hv.
    pose proof (reach_cert T n w x u a Hc Hr Hx) as Hin.
    rewrite forallb_forall in Ho. pose proof (Ho x Hx) as Ox. unfold cond_ok_from in Ox.
    rewrite Htx, forallb_forall in Ox. specialize (Ox _ Hin). simpl in Ox.
    rewrite forallb_forall in Ox.
    destruct Hφ as [Hφ | Hφ].
    - specialize (Ox t (proj2 (Hts _ _ _ Hφ))). apply andb_true_iff in Ox as [O1 _].
      rewrite Hφ in O1. exact (cond_reads_ok_sound _ _ O1 v Hv).
    - specialize (Ox t (proj1 (Hts _ _ _ Hφ))). apply andb_true_iff in Ox as [_ O2].
      rewrite Hφ in O2. exact (cond_reads_ok_sound _ _ O2 v Hv). }
  split; [apply Ok; left; reflexivity |].
  intros u a Hr. apply Ok. right.
  apply (in_map fst (cert T n w) (u, a)). exact (reach_cert T n w w u a Hc Hr (or_introl eq_refl)).
Qed.

(** The re-check carries over to a state that agrees on what its
    conditions read. *)
Lemma still_ok_transfer : forall spec s s' p others jw ov,
  still_ok spec s p others jw ov ->
  (forall j2 φ, In j2 others -> In (j_jid j2) (ov (j_jid p)) -> sp_cond spec (j_tid p) (j_tid j2) = Some φ ->
     eqon (cfp φ) s s') ->
  (forall j1 j2 φ, in_closure ov jw others p j1 -> in_closure ov jw others p j2 ->
     (sp_cond spec (j_tid j1) (j_tid j2) = Some φ \/ sp_cond spec (j_tid j2) (j_tid j1) = Some φ) ->
     eqon (cfp φ) s s') ->
  still_ok spec s' p others jw ov.
Proof.
  intros spec s s' p others jw ov [Ok1 OkF] H1 H2. split.
  - intros j2 Hj Ho. destruct (Ok1 j2 Hj Ho) as [φ [Hφ He]]. exists φ. split; [exact Hφ |].
    rewrite <- (cond_eval_on φ s s' _ _ (H1 j2 φ Hj Ho Hφ)). exact He.
  - destruct OkF as [Fx | [Ok2 Ok3]]; [left; exact Fx | right; split; [| exact Ok3]].
    intros j1 j2 C1 C2 Hne. destruct (Ok2 j1 j2 C1 C2 Hne) as [Hi | [φ12 [φ21 [E12 [V12 [E21 V21]]]]]];
      [left; exact Hi | right].
    exists φ12, φ21.
    rewrite <- (cond_eval_on φ12 s s' _ _ (H2 j1 j2 φ12 C1 C2 (or_introl E12))).
    rewrite <- (cond_eval_on φ21 s s' _ _ (H2 j1 j2 φ21 C1 C2 (or_intror E21))). auto.
Qed.

Section Trace.
Variable spec : sched_spec.

(** An action of the trace is an [act] of the acting job. *)
Lemma step_act : forall cfg e cfg2 a, config_step spec cfg e cfg2 -> actor e = Some a ->
  exists k k' o, In k (c_running cfg) /\ j_jid k = a /\ In k' (all_jobs cfg2) /\
    act (c_tasks cfg) k (c_gstate cfg) k' (c_gstate cfg2) o /\
    map cview (fork_pairs [e]) = map cview (map (fun c => (a, c)) o).
Proof.
  intros cfg e cfg2 a H Ha. destruct H; simpl in Ha; try discriminate; injection Ha as <-.
  - exists j, (setbl j body' s'), []. split; [apply in_or_app; right; left; reflexivity |].
    split; [reflexivity | split; [| split; [constructor; exact H0 | reflexivity]]].
    unfold all_jobs. simpl. apply in_or_app. left. apply in_or_app. right. left. reflexivity.
  - exists j, (after_fork j rest), [mk_child 0%nat t args (merge (j_frame j) (j_lstate j) g)].
    split; [apply in_or_app; right; left; reflexivity |].
    split; [reflexivity | split; [| split; [exact (A_Fork _ j g tid args rest t H H0) | reflexivity]]].
    unfold all_jobs. simpl. apply in_or_app. left. apply in_or_app. right. left. reflexivity.
Qed.

(** The ids after a step: the old ones, and possibly the new job's. *)
Lemma step_jids : forall cfg e cfg2 x, config_step spec cfg e cfg2 ->
  In x (jids cfg2) -> In x (jids cfg) \/ x = c_next cfg.
Proof.
  intros cfg e cfg2 x H Hx. pose proof (step_shape _ _ _ _ H) as [_ Hs]. unfold jids in *.
  destruct e as [a | a | a | a b | a | a c].
  - destruct Hs as [j [j' [rest [P1 [P2 [E1 [E2 _]]]]]]].
    apply (Permutation_in _ (perm_jids _ _ P2)) in Hx. left. apply (Permutation_in _ (Permutation_sym (perm_jids _ _ P1))).
    simpl in *. destruct Hx as [Hx | Hx]; [left; congruence | right; exact Hx].
  - destruct Hs as [j [rest [P1 [E _]]]]. rewrite E in Hx. left.
    apply (Permutation_in _ (Permutation_sym (perm_jids _ _ P1))). right. exact Hx.
  - destruct Hs as [P _]. left. exact (Permutation_in _ (Permutation_sym (perm_jids _ _ P)) Hx).
  - destruct Hs as [P _]. left. exact (Permutation_in _ (Permutation_sym (perm_jids _ _ P)) Hx).
  - destruct Hs as [P _]. left. exact (Permutation_in _ (Permutation_sym (perm_jids _ _ P)) Hx).
  - destruct Hs as [j [j' [rest [P1 [P2 [E1 [E2 [_ [Ec _]]]]]]]]].
    apply (Permutation_in _ (perm_jids _ _ P2)) in Hx. simpl in Hx.
    destruct Hx as [Hx | [Hx | Hx]].
    + left. apply (Permutation_in _ (Permutation_sym (perm_jids _ _ P1))). left. congruence.
    + right. congruence.
    + left. apply (Permutation_in _ (Permutation_sym (perm_jids _ _ P1))). right. exact Hx.
Qed.

(** Where a chained job's current record is: in the configuration, or
    the job has finished and is gone. *)
Definition cur (cfg : config) (p q : job) : Prop :=
  (exists k, In k (all_jobs cfg) /\ jeq q k) \/
  (j_body q = SKIP /\ ~ In (j_jid p) (jids cfg) /\ (j_jid p < c_next cfg)%nat).

Lemma classic_term : forall e a, {e = ETerm a} + {e <> ETerm a}.
Proof.
  intros e a. destruct e; try (right; discriminate).
  destruct (Nat.eq_dec j a) as [-> | Ne]; [left; reflexivity | right; intros E; injection E; exact Ne].
Qed.

(** A step that is not an action of p's job keeps where it is. *)
(** A waiting job after a step was waiting before, or is the new job. *)
Lemma step_waiting : forall c e c2 w2, config_step spec c e c2 -> In w2 (c_waiting c2) ->
  (exists w, In (fst w2, w) (c_waiting c)) \/ j_jid (fst w2) = c_next c.
Proof.
  intros c e c2 w2 H Hw. destruct H; simpl in *;
    try (left; exists (snd w2); destruct w2; exact Hw).
  - apply in_app_or in Hw as [Hw | [Ew | Hw]].
    + left. exists (snd w2). destruct w2. apply in_or_app. left. exact Hw.
    + left. subst w2. simpl. exists w. apply in_or_app. right. left. reflexivity.
    + left. exists (snd w2). destruct w2. apply in_or_app. right. right. exact Hw.
  - apply in_app_or in Hw as [Hw | [Ew | Hw]].
    + left. exists (snd w2). destruct w2. apply in_or_app. left. exact Hw.
    + left. subst w2. simpl. exists w. apply in_or_app. right. left. reflexivity.
    + left. exists (snd w2). destruct w2. apply in_or_app. right. right. exact Hw.
  - left. exists (snd w2). destruct w2. apply in_or_app. apply in_app_or in Hw as [Hw | Hw]; [left | right; right]; exact Hw.
  - destruct Hw as [<- | Hw]; [right; reflexivity | left; exists (snd w2); destruct w2; exact Hw].
Qed.

Lemma cur_step : forall cfg e cfg2 p q, config_step spec cfg e cfg2 -> ids_fresh cfg ->
  j_jid q = j_jid p -> actor e <> Some (j_jid p) -> cur cfg p q -> cur cfg2 p q.
Proof.
  intros cfg e cfg2 p q H Hf Eq Ha [[k [Hk Ej]] | [Hs [Hn Hl]]].
  - assert (Ek : j_jid k = j_jid p) by (destruct Ej as [E _]; congruence).
    destruct (classic_term e (j_jid p)) as [Et | Et].
    + subst e. right. pose proof (step_shape _ _ _ _ H) as [_ [j [rest [P1 [E [E1 [Es [Eg En]]]]]]]].
      assert (k = j).
      { apply (nodup_jid_eq (all_jobs cfg)); [exact (proj1 Hf) | exact Hk | | congruence].
        apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity. }
      subst k. split; [destruct Ej as [_ [_ [_ [Eb _]]]]; congruence |].
      split.
      * unfold jids. rewrite E. intros Hi. pose proof (Permutation_NoDup (perm_jids _ _ P1) (proj1 Hf)) as Hnd.
        simpl in Hnd. apply NoDup_cons_iff in Hnd as [Hni _]. apply Hni. congruence.
      * rewrite En, <- Ek. exact (proj2 Hf j Hk).
    + left. exists k. split; [| exact Ej].
      apply (step_keeps_exact spec _ _ _ H k Hk); [rewrite Ek; exact Ha |].
      intros a Ea. subst e. intros Eka. apply Et. congruence.
  - right. split; [exact Hs | split].
    + intros Hi. destruct (step_jids _ _ _ _ H Hi) as [Hi' | Ei]; [exact (Hn Hi') | lia].
    + pose proof (step_next _ _ _ _ H). lia.
Qed.


Definition ids_of (Ch : list (job * job)) : list job_id := map (fun pq => j_jid (fst pq)) Ch.

(** a is before b in L. *)
Definition before_in (L : list job_id) (a b : job_id) : Prop :=
  exists L1 L2, L = L1 ++ a :: L2 /\ In b L2.

Lemma snoc_split : forall (L L1 L2 : list job_id) a c, L ++ [c] = L1 ++ a :: L2 ->
  (L2 = [] /\ a = c /\ L1 = L) \/ exists L2', L2 = L2' ++ [c] /\ L = L1 ++ a :: L2'.
Proof.
  induction L as [| x L IH]; intros L1 L2 a c E.
  - destruct L1 as [| y L1]; simpl in E; injection E as E1 E2.
    + left. subst. auto.
    + destruct L1; discriminate.
  - destruct L1 as [| y L1]; simpl in E; injection E as E1 E2.
    + right. exists L. subst. auto.
    + destruct (IH _ _ _ _ E2) as [[-> [-> ->]] | [L2' [-> ->]]]; [left | right]; subst; auto.
      exists L2'. auto.
Qed.

Lemma before_snoc : forall L a b c, before_in (L ++ [c]) a b -> before_in L a b \/ (b = c /\ In a L).
Proof.
  intros L a b c [L1 [L2 [E Hb]]]. destruct (snoc_split _ _ _ _ _ E) as [[-> _] | [L2' [-> E']]]; [contradiction |].
  apply in_app_or in Hb as [Hb | [<- | []]].
  - left. exists L1, L2'. auto.
  - right. split; [reflexivity |]. rewrite E'. apply in_or_app. right. left. reflexivity.
Qed.

Lemma pruns_in : forall T Ch g g' K, pruns T Ch g g' K -> forall p q, In (p, q) Ch ->
  exists ga gb Kp, prun T p ga q gb Kp.
Proof.
  intros T Ch g g' K H. induction H as [g | p q rest g g1 g2 K K' R H IH]; intros p' q' Hi; [contradiction |].
  destruct Hi as [E | Hi]; [injection E as <- <-; eauto | exact (IH p' q' Hi)].
Qed.

Lemma acts_app_l : forall a l1 l2, acts a l1 -> acts a (l1 ++ l2).
Proof. intros a l1 l2 [e [He Ha]]. exists e. split; [apply in_or_app; left; exact He | exact Ha]. Qed.

Lemma acts_last : forall a l e, actor e = Some a -> acts a (l ++ [e]).
Proof. intros a l e Ha. exists e. split; [apply in_or_app; right; left; reflexivity | exact Ha]. Qed.

Lemma fork_pairs_app : forall l1 l2, fork_pairs (l1 ++ l2) = fork_pairs l1 ++ fork_pairs l2.
Proof. induction l1 as [| e l1 IH]; intros l2; [reflexivity |]. destruct e; simpl; rewrite IH; reflexivity. Qed.

Lemma ids_of_app : forall Ch1 Ch2, ids_of (Ch1 ++ Ch2) = ids_of Ch1 ++ ids_of Ch2.
Proof. intros. unfold ids_of. apply map_app. Qed.

Lemma nodup_snoc : forall (l : list job_id) x, NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof.
  intros l x H Hx. apply (Permutation_NoDup (Permutation_cons_append l x)). constructor; assumption.
Qed.

Lemma ids_jid : forall T Ch g g' K, pruns T Ch g g' K -> forall p q, In (p, q) Ch -> j_jid q = j_jid p.
Proof.
  intros T Ch g g' K H p q Hi. destruct (pruns_in _ _ _ _ _ H p q Hi) as [ga [gb [Kp R]]].
  exact (proj1 (prun_shape _ _ _ _ _ _ R)).
Qed.

Lemma in_ids_of : forall Ch p q, In (p, q) Ch -> In (j_jid p) (ids_of Ch).
Proof. intros Ch p q H. unfold ids_of. apply in_map_iff. exists (p, q). auto. Qed.

Lemma peq_ids : forall Q Q', Forall2 peq Q Q' -> map fst Q' = map fst Q /\ ids_of Q' = ids_of Q.
Proof.
  intros Q Q' H. induction H as [| x y Q Q' [E _] H [IH1 IH2]]; [split; reflexivity |].
  unfold ids_of in *. simpl. rewrite E, IH1, IH2. split; reflexivity.
Qed.



Lemma pruns_cons_inv : forall T p q rest g g2 K, pruns T ((p, q) :: rest) g g2 K ->
  exists g1 Kp KQ, prun T p g q g1 Kp /\ pruns T rest g1 g2 KQ /\ K = map (fun c => (j_jid p, c)) Kp ++ KQ.
Proof. intros T p q rest g g2 K H. inversion H; subst. eauto 7. Qed.

(** A chained job that has forked in [es1] has a run with children. *)
Lemma chain_forked : forall T Ch g0 a Kc es1 Ch1 p q Ch2 c1, pruns T Ch g0 a Kc -> NoDup (ids_of Ch) ->
  (forall r, recs r Kc = recs r (fork_pairs es1)) -> Ch = Ch1 ++ (p, q) :: Ch2 ->
  In (EFork (j_jid p) c1) es1 -> exists ga gb Kp, prun T p ga q gb Kp /\ Kp <> [].
Proof.
  intros T Ch g0 a Kc es1 Ch1 p q Ch2 c1 HR Hnd Hrec ECh Hc1. subst Ch.
  destruct (pruns_app_inv _ _ _ _ _ _ HR) as [ga [K1 [K2 [R1 [R2 EK]]]]].
  destruct (pruns_cons_inv _ _ _ _ _ _ _ R2) as [gb [Kp [KQ [Rp [RQ EK2]]]]]. subst Kc K2.
  exists ga, gb, Kp. split; [exact Rp |]. intros EKp. subst Kp.
  rewrite ids_of_app in Hnd. simpl in Hnd. apply NoDup_remove_2 in Hnd.
  assert (Hr0 : recs (j_jid p) (fork_pairs es1) <> []).
  { clear -Hc1. induction es1 as [| e0 es1 IH]; [contradiction |].
    destruct Hc1 as [-> | Hc1].
    - unfold recs. simpl. rewrite Nat.eqb_refl. discriminate.
    - destruct e0; simpl; try exact (IH Hc1).
      unfold recs in *. simpl. destruct (Nat.eqb j (j_jid p)); [discriminate | exact (IH Hc1)]. }
  apply Hr0. rewrite <- Hrec, !recs_app. simpl.
  rewrite (recs_none _ K1), (recs_none _ KQ); [reflexivity | |].
  - intros x Hx Ex. apply Hnd. apply in_or_app. right. rewrite <- Ex. exact (pruns_tags _ _ _ _ _ RQ x Hx).
  - intros x Hx Ex. apply Hnd. apply in_or_app. left. rewrite <- Ex. exact (pruns_tags _ _ _ _ _ R1 x Hx).
Qed.

(** An ancestor of a job that exists at [c] forked before [c]. *)
Lemma fork_early : forall es1 es2 c cfg' x y, trace spec c es2 cfg' -> ids_fresh c ->
  (forall q c0, In c0 (forks_of (es1 ++ es2) q) -> (q < j_jid c0)%nat) ->
  reach (forks_of (es1 ++ es2)) x y -> j_jid x <> j_jid y -> (j_jid y < c_next c)%nat ->
  exists c1, In (EFork (j_jid x) c1) es1.
Proof.
  intros es1 es2 c cfg' x y Htr Hf Hup Hr Hne Hlt.
  destruct (reach_child _ x y Hr) as [<- | [c1 [Hc1 Hr1]]]; [exfalso; exact (Hne eq_refl) |].
  apply forks_of_iff in Hc1. apply in_app_or in Hc1 as [Hc1 | Hc1]; [exists c1; exact Hc1 | exfalso].
  destruct (forks_bounds spec _ _ _ Htr Hf) as [Hb _].
  destruct (Hb _ _ (forks_of_in _ _ _ Hc1)) as [_ [Hge _]].
  destruct (reach_up _ Hup c1 y Hr1) as [<- | Hlt2]; lia.
Qed.

Lemma cur_jeq : forall cfg p q q', cur cfg p q -> jeq q q' -> cur cfg p q'.
Proof.
  intros cfg p q q' [[k [Hk Ek]] | [Hs Hn]] E.
  - left. exists k. split; [exact Hk | exact (jeq_trans _ _ _ (jeq_sym _ _ E) Ek)].
  - right. split; [destruct E as [_ [_ [_ [Eb _]]]]; congruence | exact Hn].
Qed.

(** At each recorded job's first action: the chain of the jobs recorded
    before it, ending in the state there; and the rest of the trace. *)
Definition entries (cfgS : config) (T : task_list) (g0 : state) (esf : list event) (Ch0 : list job)
                   (B : list (job * config)) (cfg' : config) : Prop :=
  forall preB p c post, B = preB ++ (p, c) :: post ->
  exists Ch Kc es1 es2, pruns T Ch g0 (c_gstate c) Kc /\ map fst Ch = Ch0 ++ map fst preB /\
    (forall p' q', In (p', q') Ch -> cur c p' q') /\ esf = es1 ++ es2 /\ trace spec c es2 cfg' /\
    first_act es2 = Some (j_jid p) /\ (forall a, In a (ids_of Ch) <-> acts a es1) /\ ids_fresh c /\
    trace spec cfgS es1 c /\ (forall r, recs r Kc = recs r (fork_pairs es1)) /\
    (forall a b, before_in (ids_of Ch) a b ->
       exists pre1 e1 pre2, es1 = pre1 ++ e1 :: pre2 /\ actor e1 = Some a /\ ~ acts b pre1 /\ acts b pre2) /\
    (forall w, In w (c_waiting c) -> ~ In (j_jid (fst w)) (ids_of Ch)).

Lemma run_wait_ne : forall c j k w, ids_fresh c -> In j (c_running c) -> In (k, w) (c_waiting c) ->
  j_jid j <> j_jid k.
Proof.
  intros c j k w [Hnd _] Hj Hk E. unfold all_jobs in Hnd. rewrite map_app in Hnd.
  apply in_split in Hj as [r1 [r2 Er]]. rewrite Er, map_app in Hnd. simpl in Hnd.
  rewrite <- app_assoc in Hnd. simpl in Hnd. apply NoDup_remove_2 in Hnd. apply Hnd.
  apply in_or_app. right. apply in_or_app. right. rewrite E. apply in_map. apply in_map_iff. exists (k, w). auto.
Qed.

(** The invariant along the trace, by induction on [blk_f]: [Ch] chains
    the runs so far of the jobs that have acted, in first-action order,
    and ends in the current shared state. *)
Lemma inv_run : forall S cfg es cfg' B, blk_f spec S cfg es cfg' B ->
  forall cfgS pre Ch g0 Kc, trace spec cfgS pre cfg -> terminal cfg' -> ids_fresh cfg ->
  (forall a, In a S <-> In a (ids_of Ch)) -> NoDup (ids_of Ch) ->
  (forall a, In a S -> acts a pre) -> (forall a, acts a pre -> In a S) ->
  pruns (c_tasks cfg) Ch g0 (c_gstate cfg) Kc ->
  (forall r, recs r Kc = recs r (fork_pairs pre)) ->
  (forall p q, In (p, q) Ch -> cur cfg p q) ->
  (forall w, In w (c_waiting cfg) -> ~ In (j_jid (fst w)) S) ->
  (forall a b, before_in (ids_of Ch) a b ->
     exists pre1 e1 pre2, pre = pre1 ++ e1 :: pre2 /\ actor e1 = Some a /\ ~ acts b pre1 /\ acts b pre2) ->
  (forall p p', In p (map fst Ch ++ map fst B) -> In p' (map fst Ch ++ map fst B) ->
     starts_within (pre ++ es) (j_jid p) (j_jid p') ->
     disjoint_fp p p' \/ (reach (forks_of (pre ++ es)) p p' /\ a1_pair p p')) ->
  (forall q c, In c (forks_of (pre ++ es) q) -> (q < j_jid c)%nat) ->
  (exists K, runs_sp (c_tasks cfg) (map fst Ch ++ map fst B) g0 (c_gstate cfg') K /\
    forall r, recs r K = recs r (fork_pairs (pre ++ es))) /\
  entries cfgS (c_tasks cfg) g0 (pre ++ es) (map fst Ch) B cfg'.
Proof.
  intros S cfg es cfg' B H.
  induction H as [S cfg | S cfg j e cfg2 es cfg' B Hstep Ha Hj HjS H IH
                 | S cfg e cfg2 es cfg' B Hstep He H IH];
    intros cfgS pre Ch g0 Kc Htp Hterm Hfresh HS Hnd Hacts Hacts2 HR Hrec Hcur Hwt Hord Hdis HFup.
  all: assert (Hbound : forall a, In a S -> (a < c_next cfg)%nat)
         by (intros a' Ha'; apply HS in Ha'; unfold ids_of in Ha'; apply in_map_iff in Ha' as [[p0 q0] [Ea' Hp0]];
             simpl in Ea'; subst a'; destruct (Hcur p0 q0 Hp0) as [[k [Hk [Ej _]]] | [_ [_ Hlt]]]; [| exact Hlt];
             rewrite <- (ids_jid _ _ _ _ _ HR p0 q0 Hp0), Ej; exact (proj2 Hfresh k Hk)).
  - (* the end: every chained job has finished *)
    split; [| intros preB p c post E; destruct preB; discriminate E].
    exists Kc. rewrite app_nil_r, app_nil_r. split; [| exact Hrec].
    apply (pruns_done _ _ _ _ _ HR). intros p q Hi.
    destruct (Hcur p q Hi) as [[k [Hk _]] | [Hs _]]; [| exact Hs].
    destruct Hterm as [Hr Hw]. unfold all_jobs in Hk. rewrite Hr, Hw in Hk. contradiction.
  - (* j acts for the first time: it joins the end of the chain *)
    destruct (step_act _ _ _ _ Hstep Ha) as [k [k' [o [Hk [Ek [Hk' [A Ef]]]]]]].
    assert (k = j).
    { apply (nodup_jid_eq (all_jobs cfg)); [exact (proj1 Hfresh) | | | exact Ek];
        unfold all_jobs; apply in_or_app; left; assumption. }
    subst k.
    pose proof (step_shape _ _ _ _ Hstep) as [HT2 _].
    assert (HjC : ~ In (j_jid j) (ids_of Ch)) by (intros Hi; apply HjS; apply HS; exact Hi).
    assert (HR1 : pruns (c_tasks cfg) [(j, k')] (c_gstate cfg) (c_gstate cfg2)
                    (map (fun c => (j_jid j, c)) (o ++ []) ++ [])).
    { econstructor; [econstructor; [exact A | constructor] | constructor]. }
    destruct (IH cfgS (pre ++ [e]) (Ch ++ [(j, k')]) g0 (Kc ++ (map (fun c => (j_jid j, c)) (o ++ []) ++ [])))
      as [[K [RK HK]] HE].
    + exact (trace_cat spec _ _ _ _ _ Htp (TR_Step _ _ _ _ _ _ Hstep (TR_Refl _ _))).
    + exact Hterm.
    + exact (step_fresh _ _ _ _ Hstep Hfresh).
    + intros a. rewrite ids_of_app. simpl. rewrite in_app_iff. simpl.
      split; [intros [<- | Ha'] | intros [Ha' | [<- | []]]]; auto.
      * left. apply HS. exact Ha'.
      * right. apply HS. exact Ha'.
    + rewrite ids_of_app. apply nodup_snoc; assumption.
    + intros a [<- | Ha']; [exact (acts_last _ _ _ Ha) | apply acts_app_l; exact (Hacts a Ha')].
    + intros a Ha'. apply acts_app_inv in Ha' as [Ha' | [e' [[<- | []] Ea']]]; [right; exact (Hacts2 a Ha') |].
      left. rewrite Ha in Ea'. injection Ea' as Ea'. exact Ea'.
    + rewrite HT2. exact (pruns_app _ _ _ _ _ HR _ _ _ HR1).
    + intros r. rewrite fork_pairs_app, !recs_app, Hrec. rewrite app_nil_r, app_nil_r. f_equal.
      symmetry. exact (recs_cview _ _ _ Ef).
    + intros p q Hi. apply in_app_or in Hi as [Hi | [E | []]].
      * apply (cur_step _ _ _ _ _ Hstep Hfresh (ids_jid _ _ _ _ _ HR p q Hi)); [| exact (Hcur p q Hi)].
        rewrite Ha. intros E. injection E as E. apply HjC. rewrite E. exact (in_ids_of _ _ _ Hi).
      * injection E as <- <-. left. exists k'. split; [exact Hk' | apply jeq_refl].
    + intros w Hw [E | Hin].
      * destruct (step_waiting _ _ _ _ Hstep Hw) as [[w0 Hw0] | En].
        -- exact (run_wait_ne _ _ _ _ Hfresh Hj Hw0 E).
        -- pose proof (proj2 Hfresh j ltac:(unfold all_jobs; apply in_or_app; left; exact Hj)). lia.
      * destruct (step_waiting _ _ _ _ Hstep Hw) as [[w0 Hw0] | En].
        -- exact (Hwt _ Hw0 Hin).
        -- pose proof (Hbound _ Hin). lia.
    + intros a b Hb. rewrite ids_of_app in Hb. simpl in Hb.
      destruct (before_snoc _ _ _ _ Hb) as [Hb' | [-> Ha']].
      * destruct (Hord a b Hb') as [pre1 [e1 [pre2 [Ep [Ea [Hn1 Hb2]]]]]].
        exists pre1, e1, (pre2 ++ [e]). split; [rewrite Ep, <- app_assoc; reflexivity |].
        split; [exact Ea | split; [exact Hn1 | apply acts_app_l; exact Hb2]].
      * destruct (Hacts a (proj2 (HS a) Ha')) as [e1 [He1 Ea]].
        apply in_split in He1 as [pre1 [pre2 Ep]].
        exists pre1, e1, (pre2 ++ [e]). split; [rewrite Ep, <- app_assoc; reflexivity |].
        split; [exact Ea | split; [| exact (acts_last _ _ _ Ha)]].
        intros Hj1. apply HjS. apply Hacts2. rewrite Ep. apply acts_app_l. exact Hj1.
    + intros p p' Hp Hp' Hi. rewrite map_app, <- app_assoc in Hp, Hp'. rewrite <- app_assoc in Hi |- *.
      exact (Hdis p p' Hp Hp' Hi).
    + intros q c Hc. rewrite <- app_assoc in Hc. exact (HFup q c Hc).
    + split; [exists K; rewrite HT2, map_app, <- app_assoc in RK; rewrite <- app_assoc in HK;
              split; [exact RK | exact HK] |].
      intros preB p c post E. destruct preB as [| x preB]; simpl in E.
      * injection E as <- <- <-. exists Ch, Kc, pre, (e :: es).
        split; [exact HR | split; [rewrite app_nil_r; reflexivity | split; [exact Hcur |]]].
        split; [reflexivity | split; [econstructor; [exact Hstep | exact (blk_f_trace _ _ _ _ _ _ H)] |]].
        split; [simpl; rewrite Ha; reflexivity | split; [| split; [exact Hfresh | split; [exact Htp | split; [exact Hrec | split; [exact Hord |]]]]]].
        { intros a. split; [intros Ha'; apply Hacts; apply HS; exact Ha' | intros Ha'; apply HS; exact (Hacts2 a Ha')]. }
        intros w Hw Hin. exact (Hwt w Hw (proj2 (HS _) Hin)).
      * injection E as <- E. destruct (HE preB p c post E) as [Ch2 [Kc2 [es1 [es2 [R2 [F2 Rest]]]]]].
        exists Ch2, Kc2, es1, es2. split; [rewrite HT2 in R2; exact R2 |]. split.
        -- rewrite F2, map_app, <- app_assoc. reflexivity.
        -- rewrite <- app_assoc in Rest. exact Rest.
  - (* not a first action *)
    pose proof (step_shape _ _ _ _ Hstep) as [HT2 _].
    pose proof (step_fresh _ _ _ _ Hstep Hfresh) as Hfresh2.
    assert (Hord2 : forall L, L = ids_of Ch -> forall a b, before_in L a b ->
              exists pre1 e1 pre2, pre ++ [e] = pre1 ++ e1 :: pre2 /\ actor e1 = Some a /\
                ~ acts b pre1 /\ acts b pre2).
    { intros L -> a b Hb. destruct (Hord a b Hb) as [pre1 [e1 [pre2 [Ep [Ea [Hn1 Hb2]]]]]].
      exists pre1, e1, (pre2 ++ [e]). split; [rewrite Ep, <- app_assoc; reflexivity |].
      split; [exact Ea | split; [exact Hn1 | apply acts_app_l; exact Hb2]]. }
    assert (Hacts2' : forall a, acts a (pre ++ [e]) -> In a S).
    { intros a Ha'. apply acts_app_inv in Ha' as [Ha' | [e' [[<- | []] Ea']]]; [exact (Hacts2 a Ha') |].
      exact (He a Ea'). }
    destruct (actor e) as [a |] eqn:Ea.
    + (* a chained job acts again: its action moves left past the jobs after it *)
      pose proof (He a eq_refl) as HaS. apply HS in HaS.
      apply in_map_iff in HaS as [[p q] [Ep Hpq]]. simpl in Ep.
      apply in_split in Hpq as [Ch1 [Ch2 ECh]].
      destruct (step_act _ _ _ _ Hstep Ea) as [k [k' [o [Hk [Ek [Hk' [A Ef]]]]]]].
      assert (Hkq : jeq k q).
      { destruct (Hcur p q (ltac:(rewrite ECh; apply in_or_app; right; left; reflexivity)))
          as [[k0 [Hk0 E0]] | [_ [Hn _]]].
        - assert (k0 = k).
          { apply (nodup_jid_eq (all_jobs cfg)); [exact (proj1 Hfresh) | exact Hk0 | | ].
            - unfold all_jobs. apply in_or_app. left. exact Hk.
            - destruct E0 as [E0 _]. rewrite <- E0, Ek, <- Ep.
              exact (ids_jid _ _ _ _ _ HR p q ltac:(rewrite ECh; apply in_or_app; right; left; reflexivity)). }
          subst k0. exact (jeq_sym _ _ E0).
        - exfalso. apply Hn. rewrite Ep, <- Ek. unfold jids. apply in_map.
          unfold all_jobs. apply in_or_app. left. exact Hk. }
      destruct (act_jeq _ _ _ _ _ _ A q Hkq) as [q1 [A1 Eq1]].
      rewrite ECh in HR. destruct (pruns_app_inv _ _ _ _ _ _ HR) as [ga [K1 [K2 [R1 [R2 EK]]]]].
      destruct (pruns_cons_inv _ _ _ _ _ _ _ R2) as [gb [Kp [KQ [Rp [RQ EK2]]]]]. subst Kc K2.
      destruct (prun_shape _ _ _ _ _ _ Rp) as [_ [_ [_ [Fq Fw]]]].
      assert (Hnd2 : NoDup (ids_of Ch1 ++ j_jid p :: ids_of Ch2))
        by (pose proof Hnd as Hn2; rewrite ECh, ids_of_app in Hn2; exact Hn2).
      assert (HpCh2 : ~ In (j_jid p) (ids_of Ch2)) by (apply NoDup_remove_2 in Hnd2; intros Hi; apply Hnd2; apply in_or_app; right; exact Hi).
      assert (HpCh1 : ~ In (j_jid p) (ids_of Ch1)) by (apply NoDup_remove_2 in Hnd2; intros Hi; apply Hnd2; apply in_or_app; left; exact Hi).
      assert (HtrE : trace spec cfg (e :: es) cfg') by (econstructor; [exact Hstep | exact (blk_f_trace _ _ _ _ _ _ H)]).
      destruct (act_past_list _ _ _ _ _ RQ q q q1 _ o A1 (incl_refl _) (incl_refl _)) as [q2 [gb' [Q' [A2 [Eq2 [RQ' FQ]]]]]].
      { intros p2 q2 Hi.
        assert (Hsw : starts_within (pre ++ e :: es) (j_jid p) (j_jid p2)).
        { split; [intros E; apply HpCh2; rewrite E; exact (in_ids_of _ _ _ Hi) |].
          destruct (Hord (j_jid p) (j_jid p2)) as [pre1 [e1 [pre2 [Epre [Ea1 [Hn1 Hp2]]]]]].
          { exists (ids_of Ch1), (ids_of Ch2). split; [rewrite ECh, ids_of_app; reflexivity | exact (in_ids_of _ _ _ Hi)]. }
          exists pre1, pre2, es, e1, e. split; [rewrite Epre, <- app_assoc; reflexivity |].
          split; [exact Ea1 | split; [rewrite Ea, Ep; reflexivity | split; [exact Hn1 | exact Hp2]]]. }
        destruct (Hdis p p2) as [D | [Hr Ha1]].
        - rewrite ECh. apply in_or_app. left. apply in_map with (f := fst) (x := (p, q)).
          apply in_or_app. right. left. reflexivity.
        - rewrite ECh. apply in_or_app. left. apply in_map with (f := fst) (x := (p2, q2)).
          apply in_or_app. right. right. exact Hi.
        - exact Hsw.
        - exact (disj_sub p q p2 Fq Fw D).
        - (* p is an ancestor of p2, which exists: p has forked *)
          assert (HKp : Kp <> []).
          { intros EKp. subst Kp.
            destruct (reach_child (forks_of (pre ++ e :: es)) p p2 Hr) as [Epp | [c1 [Hc1 Hr1]]].
            { apply HpCh2. rewrite Epp. exact (in_ids_of _ _ _ Hi). }
            apply forks_of_iff in Hc1. apply in_app_or in Hc1 as [Hc1 | Hc1].
            - (* the fork is in [pre]: p has children recorded *)
              assert (Hr0 : recs (j_jid p) (fork_pairs pre) <> []).
              { clear -Hc1. induction pre as [| e0 pre IH]; [contradiction |].
                destruct Hc1 as [-> | Hc1].
                - unfold recs. simpl. rewrite Nat.eqb_refl. discriminate.
                - destruct e0; simpl; try exact (IH Hc1).
                  unfold recs in *. simpl. destruct (Nat.eqb j (j_jid p)); [discriminate | exact (IH Hc1)]. }
              apply Hr0. rewrite <- Hrec, !recs_app. simpl.
              rewrite (recs_none _ K1), (recs_none _ KQ); [reflexivity | |].
              + intros x Hx Ex. apply HpCh2. rewrite <- Ex. exact (pruns_tags _ _ _ _ _ RQ x Hx).
              + intros x Hx Ex. apply HpCh1. rewrite <- Ex. exact (pruns_tags _ _ _ _ _ R1 x Hx).
            - (* the fork is later: its child is newer than p2 *)
              destruct (forks_bounds spec _ _ _ HtrE Hfresh) as [Hb _].
              destruct (Hb _ _ (forks_of_in _ _ _ Hc1)) as [_ [Hge _]].
              assert (Hup : forall q0 c0, In c0 (forks_of (pre ++ e :: es) q0) -> (q0 < j_jid c0)%nat) by exact HFup.
              destruct (reach_up _ Hup c1 p2 Hr1) as [<- | Hlt].
              + destruct (Hcur c1 q2 ltac:(rewrite ECh; apply in_or_app; right; right; exact Hi))
                  as [[k0 [Hk0 Ek0]] | [_ [_ Hlt]]]; [| lia].
                pose proof (proj2 Hfresh k0 Hk0). destruct Ek0 as [Ej _].
                rewrite (ids_jid _ _ _ _ _ RQ c1 q2 Hi) in Ej. lia.
              + destruct (Hcur p2 q2 ltac:(rewrite ECh; apply in_or_app; right; right; exact Hi))
                  as [[k0 [Hk0 Ek0]] | [_ [_ Hlt2]]]; [| lia].
                pose proof (proj2 Hfresh k0 Hk0). destruct Ek0 as [Ej _].
                rewrite (ids_jid _ _ _ _ _ RQ p2 q2 Hi) in Ej. lia. }
          destruct (prun_after _ _ _ _ _ _ Rp HKp) as [Ar Aw].
          exact (a1_disj p q p2 Ar Aw Ha1). }
      destruct (peq_ids _ _ FQ) as [FQ1 FQ2].
      set (Ch' := Ch1 ++ (p, q2) :: Q').
      assert (Eids : ids_of Ch' = ids_of (Ch1 ++ (p, q) :: Ch2))
        by (unfold Ch'; rewrite !ids_of_app; unfold ids_of at 2 4; simpl; fold (ids_of Q'); fold (ids_of Ch2); rewrite FQ2; reflexivity).
      assert (Efst : map fst Ch' = map fst (Ch1 ++ (p, q) :: Ch2))
        by (unfold Ch'; rewrite !map_app; simpl; rewrite FQ1; reflexivity).
      destruct (IH cfgS (pre ++ [e]) Ch' g0 (K1 ++ (map (fun c => (j_jid p, c)) (Kp ++ o) ++ KQ)))
        as [[K [RK HK]] HE].
      * exact (trace_cat spec _ _ _ _ _ Htp (TR_Step _ _ _ _ _ _ Hstep (TR_Refl _ _))).
      * exact Hterm.
      * exact Hfresh2.
      * intros a'. rewrite Eids, <- ECh. exact (HS a').
      * rewrite Eids, <- ECh. exact Hnd.
      * intros a' Ha'. apply acts_app_l. exact (Hacts a' Ha').
      * exact Hacts2'.
      * rewrite HT2. apply (pruns_app _ _ _ _ _ R1). econstructor; [| exact RQ'].
        exact (prun_snoc _ _ _ _ _ _ _ _ _ Rp A2).
      * intros r. rewrite fork_pairs_app, (recs_app r (fork_pairs pre)), <- Hrec, (recs_cview _ _ _ Ef).
        rewrite map_app, !recs_app. rewrite <- Ep.
        destruct (Nat.eq_dec (j_jid p) r) as [<- | Hr].
        -- rewrite (recs_none _ KQ); [rewrite !app_nil_r, <- !app_assoc; reflexivity |].
           intros x Hx Ex. apply HpCh2. rewrite <- Ex. exact (pruns_tags _ _ _ _ _ RQ x Hx).
        -- repeat rewrite (recs_tag_other _ _ _ Hr). simpl. rewrite !app_nil_r. reflexivity.
      * intros p2 q3 Hi. unfold Ch' in Hi. apply in_app_or in Hi as [Hi | [E | Hi]].
        -- apply (cur_step _ _ _ _ _ Hstep Hfresh (ids_jid _ _ _ _ _ R1 p2 q3 Hi));
             [| apply Hcur; rewrite ECh; apply in_or_app; left; exact Hi].
           rewrite Ea, <- Ep. intros E. injection E as E. apply HpCh1. rewrite E. exact (in_ids_of _ _ _ Hi).
        -- injection E as <- <-. left. exists k'. split; [exact Hk' |].
           exact (jeq_sym _ _ (jeq_trans _ _ _ Eq1 Eq2)).
        -- destruct (peq_in_r _ _ _ FQ Hi) as [[p3 q4] [Hi' [Ep3 Eq4]]]. simpl in Ep3, Eq4. subst p3.
           apply (cur_jeq _ _ q4 _); [| exact Eq4].
           apply (cur_step _ _ _ _ _ Hstep Hfresh (ids_jid _ _ _ _ _ RQ p2 q4 Hi'));
             [| apply Hcur; rewrite ECh; apply in_or_app; right; right; exact Hi'].
           rewrite Ea, <- Ep. intros E. injection E as E. apply HpCh2. rewrite E. exact (in_ids_of _ _ _ Hi').
      * intros w Hw Hin. destruct (step_waiting _ _ _ _ Hstep Hw) as [[w0 Hw0] | En].
        -- exact (Hwt _ Hw0 Hin).
        -- pose proof (Hbound _ Hin). lia.
      * intros a' b Hb. rewrite Eids, <- ECh in Hb. exact (Hord2 _ eq_refl a' b Hb).
      * intros p2 p3 Hp2 Hp3 Hi. rewrite Efst, <- ECh in Hp2, Hp3. rewrite <- app_assoc in Hi |- *.
        exact (Hdis p2 p3 Hp2 Hp3 Hi).
      * intros q0 c0 Hc. rewrite <- app_assoc in Hc. exact (HFup q0 c0 Hc).
      * split; [exists K; rewrite HT2, Efst, <- ECh in RK; rewrite <- app_assoc in HK;
                split; [exact RK | exact HK] |].
        intros preB p' c post E. destruct (HE preB p' c post E) as [Ch3 [Kc3 [es1 [es2 [R3 [F3 Rest]]]]]].
        exists Ch3, Kc3, es1, es2. split; [rewrite HT2 in R3; exact R3 |]. split.
        -- rewrite F3, Efst, <- ECh. reflexivity.
        -- rewrite <- app_assoc in Rest. exact Rest.
    + (* not an action: the state, the records and the forks stay *)
      destruct (nonact_state spec cfg e cfg2 [] Hstep Ea) as [Eg Efp].
      destruct (IH cfgS (pre ++ [e]) Ch g0 Kc) as [[K [RK HK]] HE].
      * exact (trace_cat spec _ _ _ _ _ Htp (TR_Step _ _ _ _ _ _ Hstep (TR_Refl _ _))).
      * exact Hterm.
      * exact Hfresh2.
      * exact HS.
      * exact Hnd.
      * intros a' Ha'. apply acts_app_l. exact (Hacts a' Ha').
      * exact Hacts2'.
      * rewrite HT2, Eg. exact HR.
      * intros r. rewrite fork_pairs_app, Efp, app_nil_r. exact (Hrec r).
      * intros p q Hi. apply (cur_step _ _ _ _ _ Hstep Hfresh (ids_jid _ _ _ _ _ HR p q Hi)); [| exact (Hcur p q Hi)].
        rewrite Ea. discriminate.
      * intros w Hw Hin. destruct (step_waiting _ _ _ _ Hstep Hw) as [[w0 Hw0] | En].
        -- exact (Hwt _ Hw0 Hin).
        -- pose proof (Hbound _ Hin). lia.
      * intros a' b Hb. exact (Hord2 _ eq_refl a' b Hb).
      * intros p p' Hp Hp' Hi. rewrite <- app_assoc in Hi |- *. exact (Hdis p p' Hp Hp' Hi).
      * intros q0 c0 Hc. rewrite <- app_assoc in Hc. exact (HFup q0 c0 Hc).
      * split; [exists K; rewrite HT2 in RK; rewrite <- app_assoc in HK; split; [exact RK | exact HK] |].
        intros preB p c post E. destruct (HE preB p c post E) as [Ch2 [Kc2 [es1 [es2 [R2 [F2 Rest]]]]]].
        exists Ch2, Kc2, es1, es2. split; [rewrite HT2 in R2; exact R2 | split; [exact F2 |]].
        rewrite <- app_assoc in Rest. exact Rest.
Qed.

End Trace.

(** Running the recorded jobs one at a time, in first-action order, gives
    the trace's final state and records each job's forks, in order, when
    a job that starts while another runs is disjoint from it, or is its
    descendant and (A1) holds.  This is [first_action_run] without
    [contiguous_f]; the second part gives the chain at each first action. *)
Theorem interleave_inv : forall spec cfg es cfg' B,
  terminal cfg' -> ids_fresh cfg -> blk_f spec [] cfg es cfg' B ->
  (forall p p', In p (map fst B) -> In p' (map fst B) -> starts_within es (j_jid p) (j_jid p') ->
     disjoint_fp p p' \/ (reach (forks_of es) p p' /\ a1_pair p p')) ->
  (exists K, runs_sp (c_tasks cfg) (map fst B) (c_gstate cfg) (c_gstate cfg') K /\
     forall r, recs r K = recs r (fork_pairs es)) /\
  entries spec cfg (c_tasks cfg) (c_gstate cfg) es [] B cfg'.
Proof.
  intros spec cfg es cfg' B Hterm Hfresh HB Hdis.
  destruct (forks_bounds spec cfg es cfg' (blk_f_trace _ _ _ _ _ _ HB) Hfresh) as [Hb _].
  exact (inv_run spec [] cfg es cfg' B HB cfg [] [] (c_gstate cfg) [] (TR_Refl _ _) Hterm Hfresh
           (fun a => iff_refl _) (NoDup_nil _) (fun a H => False_ind _ H)
           (fun a H => match H with ex_intro _ e (conj He _) => False_ind _ He end) (PS_Nil _ _)
           (fun r => eq_refl) (fun p q H => False_ind _ H) (fun w _ H => H)
           (fun a b H => match H with ex_intro _ L1 (ex_intro _ L2 (conj E _)) =>
                           False_ind _ (app_cons_not_nil L1 L2 a E) end)
           Hdis (fun q c Hc => proj1 (Hb q c Hc))).
Qed.

(* ================================================================= *)
(** * 4. The Facts in First-Action Order *)
(* ================================================================= *)

Section Facts.
Variable spec : sched_spec.
Variable before : job -> job -> Prop.

(** The facts hold along the order when they hold at each job in the
    state where the jobs before it end. *)
Lemma facts_build : forall (B : list (job * config)) g0,
  (forall pre p c post cs, B = pre ++ (p, c) :: post -> runs_seq (map fst pre) g0 cs ->
     facts_at before (indep_s spec) (cond_s spec) p (map fst post) cs) ->
  facts before (indep_s spec) (cond_s spec) (map fst B) g0.
Proof.
  induction B as [| [p c] B IH]; intros g0 H; simpl; [constructor |].
  constructor; [exact (H (@nil (job * config)) p c B g0 eq_refl (RS_Nil g0)) |].
  intros s' R. apply IH. intros pre p' c' post cs E Rs.
  apply (H ((p, c) :: pre) p' c' post cs); [rewrite E; reflexivity |].
  simpl. apply runs_seq_cons. exists s'. split; [exact R | exact Rs].
Qed.

(** A job that has overtaken nothing at its first action is independent
    of every job that precedes it in program order and starts later: the
    facts hold in any state. *)
Lemma facts_free : forall p c post, waits_at spec before p c post -> In p (c_running c) -> ids_fresh c ->
  c_over c (j_jid p) = [] -> forall s, facts_at before (indep_s spec) (cond_s spec) p (map fst post) s.
Proof.
  intros p c post Hw Hp Hf Ho s. left. intros y Hy Hb. left. unfold indep_s.
  destruct (sp_dep spec p y) eqn:E1, (sp_dep spec y p) eqn:E2; try (split; reflexivity); exfalso;
  (assert (Hd : sp_dep spec y p = true \/ sp_dep spec p y = true) by (first [left; exact E2 | right; exact E1]));
  (assert (Hpc : In p (all_jobs c)) by (unfold all_jobs; apply in_or_app; left; exact Hp));
  destruct (Hw p Hpc (or_introl eq_refl) y Hy Hb Hd) as [[a0 [_ [_ [Hov | [w [Hw' _]]]]]] | [w [Hw' _]]];
  try (rewrite Ho in Hov; exact Hov); exact (running_not_waiting c p w Hf Hp Hw').
Qed.

End Facts.

Lemma first_act_split : forall es b, first_act es = Some b -> forall x, acts x es -> x <> b ->
  exists es2a e es2b, es = es2a ++ e :: es2b /\ actor e = Some b /\ acts x es2b.
Proof.
  induction es as [| e es IH]; intros b H x [e' [He' Hx]] Hne; [discriminate |].
  simpl in H. destruct (actor e) as [b' |] eqn:Eb.
  - injection H as <-. exists [], e, es. split; [reflexivity | split; [exact Eb |]].
    destruct He' as [<- | He']; [rewrite Eb in Hx; injection Hx as Hx; exfalso; exact (Hne (eq_sym Hx)) |].
    exists e'. split; assumption.
  - destruct He' as [<- | He']; [rewrite Eb in Hx; discriminate |].
    destruct (IH b H x (ex_intro _ e' (conj He' Hx)) Hne) as [es2a [e2 [es2b [E [Ea Hb]]]]].
    exists (e :: es2a), e2, es2b. split; [rewrite E; reflexivity | split; assumption].
Qed.

(* ================================================================= *)
(** * 5. The Execution Ends Where the Sequential Run Does *)
(* ================================================================= *)



(* ================================================================= *)
(** * 5b. (A1) for an Ancestor and Its Descendant *)
(* ================================================================= *)

Section AncA1.
Variable spec : sched_spec.
Variables (cfg0 cfg' : config) (es0 : list event) (j0 : job).
Hypothesis Htr0 : trace spec cfg0 es0 cfg'.
Hypothesis Hf0 : ids_fresh cfg0.
Hypothesis Hall0 : all_jobs cfg0 = [j0].
Hypothesis Hot : of_task (c_tasks cfg0) 0%nat j0.
Hypothesis Hsp : spawn_ok_all (c_tasks cfg0) 0%nat.
Hypothesis Hspc : spawn_cond_ok_all spec (c_tasks cfg0) 0%nat.

Let T := c_tasks cfg0.
Let U := trace_jobs cfg0 es0.
Let F := forks_of es0.

(** The task whose code a job runs: task 0 for the initial job. *)
Definition Wt (z : job) : task_id := if Nat.eqb (j_jid z) (j_jid j0) then 0%nat else j_tid z.

Definition NJ (c : config) : Prop :=
  forall k, In k (all_jobs c) -> nj_all (Footprint.reach T (Wt k)) (j_body k).

Lemma step_nj : forall c e c2, config_step spec c e c2 -> c_tasks c = T ->
  (j_jid j0 < c_next c)%nat -> NJ c -> NJ c2.
Proof.
  intros c e c2 H HT Hlt Hn k Hk. unfold NJ, all_jobs in *.
  destruct H; simpl in *; repeat (rewrite map_app in * || rewrite in_app_iff in * || simpl in * );
    try (apply Hn; repeat (rewrite map_app || rewrite in_app_iff || simpl); tauto).
  - destruct Hk as [[Hk | [<- | Hk]] | Hk];
      try (apply Hn; repeat (rewrite map_app || rewrite in_app_iff || simpl); tauto).
    pose proof (Hn j ltac:(repeat (rewrite map_app || rewrite in_app_iff || simpl); tauto)) as Hj.
    unfold Wt in *. simpl. destruct (multi_shape _ _ _ _ (MS_Step _ _ _ _ _ _ H0 (MS_Refl _ _))) as [_ [_ [_ [_ Hp]]]].
    exact (Hp _ Hj).
  - destruct Hk as [[Hk | [<- | Hk]] | Hk];
      try (apply Hn; repeat (rewrite map_app || rewrite in_app_iff || simpl); tauto).
    + pose proof (Hn j ltac:(repeat (rewrite map_app || rewrite in_app_iff || simpl); tauto)) as Hj.
      unfold Wt in *. simpl. exact (proj2 ((proj2 (proj2 (proj2 (proj2 (head_shape _ _ _ _ H))))) _ Hj)).
    + destruct Hk as [<- | Hk]; [| apply Hn; repeat (rewrite map_app || rewrite in_app_iff || simpl); tauto].
      unfold Wt, mk_child. simpl. destruct (Nat.eqb n (j_jid j0)) eqn:E; [apply Nat.eqb_eq in E; lia |].
      apply nj_all_in. intros u a Hin. eapply R_dir; [| exact Hin].
      rewrite <- HT. destruct (find_task_id _ _ _ H0) as [Et _]. rewrite Et. exact H0.
Qed.

(** A job with the same id and task as a job of the next configuration. *)
Lemma step_trace_jobs : forall c e c2 es z, config_step spec c e c2 -> In z (trace_jobs c2 es) ->
  exists z0, In z0 (trace_jobs c (e :: es)) /\ j_jid z0 = j_jid z /\ j_tid z0 = j_tid z.
Proof.
  intros c e c2 es z H Hz. unfold trace_jobs in *. apply in_app_or in Hz as [Hz | Hz].
  - destruct (step_origin2 spec _ _ _ H z Hz) as [Hc | [[z0 [Hz0 [E0 [T0 _]]]] | [z0 [_ [Ee _]]]]].
    + exists z. split; [apply in_or_app; left; exact Hc | auto].
    + exists z0. split; [apply in_or_app; left; exact Hz0 | auto].
    + exists z. subst e. split; [apply in_or_app; right; left; reflexivity | auto].
  - exists z. split; [apply in_or_app; right; destruct e; simpl; try right; exact Hz | auto].
Qed.

(** Each fork spawns a task that the forking job's task reaches. *)
Lemma fork_reach : forall c es c', trace spec c es c' -> c_tasks c = T -> (j_jid j0 < c_next c)%nat -> NJ c ->
  forall q ch, In (EFork q ch) es -> exists z0 args t σ,
    In z0 (trace_jobs c es) /\ j_jid z0 = q /\ Footprint.reach T (Wt z0) (t_id t) args /\
    find_task T (t_id t) = Some t /\ ch = mk_child (j_jid ch) t args σ.
Proof.
  intros c es c' H. induction H as [c | c e c2 es c3 Hs H IH]; intros HT Hlt Hn q ch Hin; [contradiction |].
  destruct Hin as [-> | Hin].
  - destruct (step_fork _ _ _ _ _ Hs) as [j [rest [tid [args [body [t [P1 [_ [Ej [Hh [Ht [Ec _]]]]]]]]]]]].
    assert (Hj : In j (all_jobs c)) by (apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity).
    destruct (find_task_id _ _ _ Ht) as [Et _].
    exists j, args, t, (merge (j_frame j) (j_lstate j) (c_gstate c)).
    split; [unfold trace_jobs; apply in_or_app; left; exact Hj | split; [exact Ej |]].
    split; [| split; [rewrite <- HT, Et; exact Ht | rewrite Ec; reflexivity]].
    rewrite Et. exact (proj1 ((proj2 (proj2 (proj2 (proj2 (head_shape _ _ _ _ Hh))))) _ (Hn j Hj))).
  - pose proof (step_shape _ _ _ _ Hs) as [HT2 _].
    pose proof (step_next _ _ _ _ Hs) as Hn2.
    destruct (IH (eq_trans HT2 HT) ltac:(lia) (step_nj _ _ _ Hs HT Hlt Hn) q ch Hin)
      as [z0 [args [t [σ [Hz0 [Eq [Hr [Ht Ec]]]]]]]].
    destruct (step_trace_jobs _ _ _ _ _ Hs Hz0) as [z1 [Hz1 [E1 T1]]].
    exists z1, args, t, σ. split; [exact Hz1 | split; [congruence |]].
    split; [| split; assumption]. unfold Wt. rewrite E1, T1. exact Hr.
Qed.

Lemma nodup_U : NoDup (map j_jid U).
Proof. exact (trace_jobs_nodup spec _ _ _ Htr0 Hf0). Qed.

Lemma root_lt : (j_jid j0 < c_next cfg0)%nat.
Proof. apply (proj2 Hf0). rewrite Hall0. left. reflexivity. Qed.

Lemma NJ0 : NJ cfg0.
Proof.
  intros k Hk. rewrite Hall0 in Hk. destruct Hk as [<- | []].
  unfold Wt. rewrite Nat.eqb_refl. destruct Hot as [tw [_ [_ [_ Nj]]]]. exact Nj.
Qed.

Lemma forked_jid : forall z, In z (forked es0) -> j_jid z <> j_jid j0.
Proof.
  intros z H E. destruct (forks_bounds spec _ _ _ Htr0 Hf0) as [_ [_ Hb]].
  pose proof (Hb z H). pose proof root_lt. lia.
Qed.

Lemma reach_in_U : forall x y, reach F x y -> In x U -> In y U.
Proof.
  intros x y H Hx. induction H as [| y z H IH Hz]; [exact Hx |].
  unfold U, trace_jobs. apply in_or_app. right. exact (forks_of_forked _ _ _ Hz).
Qed.

(** A descendant runs code of a task that its ancestor's task reaches. *)
Lemma anc_task : forall x y, reach F x y -> In x U -> j_jid x <> j_jid y ->
  exists a t σ, Footprint.reach T (Wt x) (t_id t) a /\ find_task T (t_id t) = Some t /\
    y = mk_child (j_jid y) t a σ.
Proof.
  intros x y H Hx. induction H as [| y' y'' H IH Hy]; intros Hne; [contradiction |].
  apply forks_of_iff in Hy.
  destruct (fork_reach _ _ _ Htr0 eq_refl root_lt NJ0 _ _ Hy) as [z0 [args [t [σ [Hz0 [Eq [Hr [Ht Ec]]]]]]]].
  exists args, t, σ. split; [| split; [exact Ht | exact Ec]].
  destruct (Nat.eq_dec (j_jid x) (j_jid y')) as [E | E].
  - assert (z0 = x) by (apply (nodup_jid_eq U); [exact nodup_U | exact Hz0 | exact Hx | congruence]).
    subst z0. exact Hr.
  - destruct (IH E) as [a' [t' [σ' [Hr' [Ht' Ec']]]]].
    assert (Hy' : In y' U) by exact (reach_in_U _ _ H Hx).
    assert (z0 = y') by (apply (nodup_jid_eq U); [exact nodup_U | exact Hz0 | exact Hy' | exact Eq]).
    subst z0. apply (Footprint.R_tr _ _ _ _ _ _ Hr'). unfold Wt in Hr.
    destruct (Nat.eqb (j_jid y') (j_jid j0)) eqn:Er.
    + exfalso. apply Nat.eqb_eq in Er. apply (forked_jid y'); [| exact Er].
      destruct H as [| y0 y1 H0 Hy1]; [exfalso; exact (E eq_refl) | exact (forks_of_forked _ _ _ Hy1)].
    + rewrite Ec' in Hr. simpl in Hr. exact Hr.
Qed.

Lemma j0_in_U : In j0 U.
Proof. unfold U, trace_jobs. rewrite Hall0. left. reflexivity. Qed.

Lemma Wt_j0 : Wt j0 = 0%nat.
Proof. unfold Wt. rewrite Nat.eqb_refl. reflexivity. Qed.

(** Every job of the trace runs code of its task, and (A1) holds there. *)
Lemma U_task : forall x, In x U -> of_task T (Wt x) x /\ spawn_ok_all T (Wt x).
Proof.
  intros x Hx. destruct (Nat.eq_dec (j_jid x) (j_jid j0)) as [E | E].
  - assert (x = j0) by (apply (nodup_jid_eq U); [exact nodup_U | exact Hx | exact j0_in_U | exact E]).
    subst x. rewrite Wt_j0. split; [exact Hot | exact Hsp].
  - assert (Hfx : In x (forked es0)).
    { unfold U, trace_jobs in Hx. rewrite Hall0 in Hx. destruct Hx as [<- | Hx]; [exfalso; exact (E eq_refl) | exact Hx]. }
    destruct (forked_job_of spec _ _ _ Htr0 x Hfx) as [t [Ht [Hb _]]].
    assert (EW : Wt x = j_tid x) by (unfold Wt; apply Nat.eqb_neq in E; rewrite E; reflexivity).
    rewrite EW. split; [exact (of_task_root _ _ _ x Ht Hb) |].
    assert (Hr0 : reach F j0 x).
    { apply (trace_reach spec _ _ _ Htr0 F j0 (forks_of_in es0)); [| exact Hfx].
      intros a Ha. unfold Linearization.jids in Ha. rewrite Hall0 in Ha. destruct Ha as [<- | []].
      exists j0. split; [constructor | reflexivity]. }
    destruct (anc_task j0 x Hr0 j0_in_U (fun H => E (eq_sym H))) as [a [t' [σ [Hr [Ht' Ex]]]]].
    rewrite Wt_j0 in Hr. assert (Et : j_tid x = t_id t') by (rewrite Ex; reflexivity). rewrite Et.
    destruct Hsp as [_ Hall]. split; [exact (Hall _ _ Hr) |].
    intros u a' Hr'. apply (Hall u a'). exact (Footprint.R_tr _ _ _ _ _ _ Hr Hr').
Qed.

(** (A1) for an ancestor and its descendant, from [spawn_ok_all]. *)
Theorem anc_a1 : forall x y, In x U -> reach F x y -> j_jid x <> j_jid y -> a1_pair x y.
Proof.
  intros x y Hx Hr Hne. destruct (U_task x Hx) as [[tw [Htw [Ar [Aw _]]]] [Hs _]].
  destruct (anc_task x y Hr Hx Hne) as [a [t [σ [Hrt [Ht Ey]]]]].
  destruct (Hs tw Htw (t_id t) a t Hrt Ht) as [N1 N2].
  split; intros v Hv Hin; rewrite Ey in Hv; unfold shwr, shfp, mk_child in Hv; simpl in Hv.
  - exact (N1 v Hv (Ar v Hin)).
  - exact (N2 v Hv (Aw v Hin)).
Qed.

Lemma U_cond : forall x, In x U -> spawn_cond_ok_all spec T (Wt x).
Proof.
  intros x Hx. destruct (Nat.eq_dec (j_jid x) (j_jid j0)) as [E | E].
  - assert (x = j0) by (apply (nodup_jid_eq U); [exact nodup_U | exact Hx | exact j0_in_U | exact E]).
    subst x. rewrite Wt_j0. exact Hspc.
  - assert (Hfx : In x (forked es0)).
    { unfold U, trace_jobs in Hx. rewrite Hall0 in Hx. destruct Hx as [<- | Hx]; [exfalso; exact (E eq_refl) | exact Hx]. }
    assert (EW : Wt x = j_tid x) by (unfold Wt; apply Nat.eqb_neq in E; rewrite E; reflexivity).
    rewrite EW.
    assert (Hr0 : reach F j0 x).
    { apply (trace_reach spec _ _ _ Htr0 F j0 (forks_of_in es0)); [| exact Hfx].
      intros a Ha. unfold Linearization.jids in Ha. rewrite Hall0 in Ha. destruct Ha as [<- | []].
      exists j0. split; [constructor | reflexivity]. }
    destruct (anc_task j0 x Hr0 j0_in_U (fun H => E (eq_sym H))) as [a [t' [σ [Hr [Ht' Ex]]]]].
    rewrite Wt_j0 in Hr. assert (Et : j_tid x = t_id t') by (rewrite Ex; reflexivity). rewrite Et.
    destruct Hspc as [_ Hall]. split; [exact (Hall _ _ Hr) |].
    intros u a' Hr'. apply (Hall u a'). exact (Footprint.R_tr _ _ _ _ _ _ Hr Hr').
Qed.

(** (A1) for the conditions, from [spawn_cond_ok_all]. *)
Theorem anc_a1_cond : forall x y, In x U -> reach F x y -> j_jid x <> j_jid y -> a1_cond spec x y.
Proof.
  intros x y Hx Hr Hne t' φ Hφ v Hv Hin.
  destruct (U_task x Hx) as [[tw [Htw [_ [Aw _]]]] _].
  destruct (anc_task x y Hr Hx Hne) as [a [t [σ [Hrt [Ht Ey]]]]].
  destruct (U_cond x Hx) as [Sc _].
  assert (Ety : j_tid y = t_id t) by (rewrite Ey; reflexivity). rewrite Ety in Hφ.
  exact (Sc tw Htw (t_id t) a Hrt t' φ Hφ v Hv (Aw v Hin)).
Qed.

End AncA1.

(* ================================================================= *)
(** * 5c. What (S') Rests On *)
(* ================================================================= *)

(** SC_Local's re-check and the other running jobs' quiet, at a job's
    first local step. *)
Lemma local_still_quiet : forall spec cfg j cfg2,
  config_step spec cfg (ELocal (j_jid j)) cfg2 -> In j (c_running cfg) -> ids_fresh cfg ->
  exists jr1 jr2, c_running cfg = jr1 ++ j :: jr2 /\
    still_ok spec (c_gstate cfg) j (jr1 ++ jr2 ++ map fst (c_waiting cfg)) (c_waiting cfg) (c_over cfg) /\
    quiet spec j (jr1 ++ jr2) (jr1 ++ jr2 ++ map fst (c_waiting cfg)) (c_waiting cfg) (c_over cfg).
Proof.
  intros spec cfg j cfg2 H Hj Hfresh. inversion H as [jr1 j0 jr2 jw g T n ov body' s' Hok Hst Hq E0 E1 E2 | | | | |].
  subst. simpl in *.
  assert (j0 = j).
  { apply (nodup_jid_eq (all_jobs {| c_running := jr1 ++ j0 :: jr2; c_waiting := jw;
                                     c_gstate := g; c_tasks := T; c_next := n; c_over := ov |}));
      [exact (proj1 Hfresh) | | | exact E1];
      unfold all_jobs; simpl; apply in_or_app; left; [apply in_or_app; right; left; reflexivity | exact Hj]. }
  subst j0. exists jr1, jr2. auto.
Qed.

(** Ancestry in the fork tree is decidable for the jobs of a trace. *)
Fixpoint reachb (F : job_id -> list job) (fuel : nat) (a b : job_id) : bool :=
  Nat.eqb a b || match fuel with
                 | O => false
                 | S f => existsb (fun c => reachb F f (j_jid c) b) (F a)
                 end.

Lemma reachb_mono : forall F n m a b, (n <= m)%nat -> reachb F n a b = true -> reachb F m a b = true.
Proof.
  intros F n. induction n as [| n IH]; intros m a b Hle H; simpl in H.
  - destruct m; simpl; rewrite Bool.orb_false_r in H; rewrite H; reflexivity.
  - destruct m as [| m]; [lia |]. simpl. apply Bool.orb_true_iff in H as [H | H]; [rewrite H; reflexivity |].
    apply Bool.orb_true_iff. right. apply existsb_exists in H as [c [Hc Hr]].
    apply existsb_exists. exists c. split; [exact Hc | apply (IH m); [lia | exact Hr]].
Qed.

Lemma reach_reachb : forall F, (forall p c, In c (F p) -> (p < j_jid c)%nat) ->
  forall n x y, (j_jid y - j_jid x <= n)%nat -> reach F x y -> reachb F n (j_jid x) (j_jid y) = true.
Proof.
  intros F Hup n. induction n as [| n IH]; intros x y Hle H;
    destruct (reach_child F x y H) as [<- | [c [Hc Hr]]];
    try (simpl; rewrite Nat.eqb_refl; reflexivity).
  - pose proof (Hup _ _ Hc). destruct (reach_up F Hup c y Hr) as [<- | Hl]; lia.
  - simpl. apply Bool.orb_true_iff. right. apply existsb_exists. exists c. split; [exact Hc |].
    pose proof (Hup _ _ Hc). apply IH; [| exact Hr].
    destruct (reach_up F Hup c y Hr) as [<- | Hl]; lia.
Qed.

Lemma reachb_sound : forall F U, NoDup (map j_jid U) -> (forall p c, In c (F p) -> In c U) ->
  forall n x y, In x U -> In y U -> reachb F n (j_jid x) (j_jid y) = true -> reach F x y.
Proof.
  intros F U Hnd HFU n. induction n as [| n IH]; intros x y Hx Hy H; simpl in H.
  - rewrite Bool.orb_false_r in H. apply Nat.eqb_eq in H.
    rewrite (nodup_jid_eq U x y Hnd Hx Hy H). constructor.
  - apply Bool.orb_true_iff in H as [H | H].
    + apply Nat.eqb_eq in H. rewrite (nodup_jid_eq U x y Hnd Hx Hy H). constructor.
    + apply existsb_exists in H as [c [Hc Hr]].
      apply (reach_trans F x c y); [exact (R_child F x x c (R_self F x) Hc) |].
      exact (IH c y (HFU _ _ Hc) Hy Hr).
Qed.

Lemma reach_dec : forall F U, NoDup (map j_jid U) -> (forall p c, In c (F p) -> In c U) ->
  (forall p c, In c (F p) -> (p < j_jid c)%nat) ->
  forall x y, In x U -> In y U -> reach F x y \/ ~ reach F x y.
Proof.
  intros F U Hnd HFU Hup x y Hx Hy.
  destruct (reachb F (j_jid y - j_jid x) (j_jid x) (j_jid y)) eqn:E.
  - left. exact (reachb_sound F U Hnd HFU _ x y Hx Hy E).
  - right. intros Hr. rewrite (reach_reachb F Hup _ x y (le_n _) Hr) in E. discriminate.
Qed.

(** An action before a job's first action is in the events before it. *)
Lemma before_first : forall b es1 es2 pre e1 rest a,
  es1 ++ es2 = pre ++ e1 :: rest -> first_act es2 = Some b -> ~ acts b pre -> actor e1 = Some a -> a <> b ->
  In e1 es1.
Proof.
  intros b es1. induction es1 as [| x es1 IH]; intros es2 pre e1 rest a E Hf Hn Ha Hab.
  - simpl in E. exfalso. subst es2. induction pre as [| y pre IHp]; simpl in Hf.
    + rewrite Ha in Hf. injection Hf as Hf. exact (Hab Hf).
    + destruct (actor y) as [c |] eqn:Ey.
      * injection Hf as <-. apply Hn. exists y. split; [left; reflexivity | exact Ey].
      * apply IHp; [exact Hf |]. intros [z [Hz Ez]]. apply Hn. exists z. split; [right; exact Hz | exact Ez].
  - destruct pre as [| y pre]; simpl in E; injection E as <- E; [left; reflexivity | right].
    apply (IH es2 pre e1 rest a E Hf); [| exact Ha | exact Hab].
    intros [z [Hz Ez]]. apply Hn. exists z. split; [right; exact Hz | exact Ez].
Qed.

(** An action after an action of a job is in the events from its first one. *)
Lemma after_first : forall b X Y A ep R e, X ++ Y = A ++ ep :: R -> ~ acts b X -> actor ep = Some b ->
  In e R -> In e Y.
Proof.
  intros b X. induction X as [| x X IH]; intros Y A ep R e E Hn Ha Hin.
  - simpl in E. subst Y. apply in_or_app. right. right. exact Hin.
  - destruct A as [| y A]; simpl in E; injection E as Ex E.
    + exfalso. apply Hn. exists x. split; [left; reflexivity | rewrite Ex; exact Ha].
    + apply (IH Y A ep R e E); [| exact Ha | exact Hin].
      intros [z [Hz Ez]]. apply Hn. exists z. split; [right; exact Hz | exact Ez].
Qed.

(** A strict order sorting a list orders any two of its elements. *)
Lemma SS_total : forall (R : job -> job -> Prop) L x y, StronglySorted R L -> In x L -> In y L -> x <> y ->
  R x y \/ R y x.
Proof.
  intros R L. induction L as [| z L IH]; intros x y H Hx Hy Hne; [contradiction |].
  apply StronglySorted_inv in H as [H Hz]. rewrite Forall_forall in Hz.
  destruct Hx as [<- | Hx], Hy as [<- | Hy].
  - exfalso. exact (Hne eq_refl).
  - left. exact (Hz y Hy).
  - right. exact (Hz x Hx).
  - exact (IH x y H Hx Hy Hne).
Qed.


(** A job's ancestor acts before it: it forks the job's line before the
    job exists. *)
Lemma anc_first : forall spec cfg es cfg' x y pre e1 rest, trace spec cfg es cfg' -> ids_fresh cfg ->
  es = pre ++ e1 :: rest -> actor e1 = Some (j_jid y) ->
  reach (forks_of es) x y -> j_jid x <> j_jid y -> acts (j_jid x) pre.
Proof.
  intros spec cfg es cfg' x y pre e1 rest Htr Hf E Ha Hr Hne.
  assert (Hup : forall q c, In c (forks_of es q) -> (q < j_jid c)%nat)
    by (intros q c Hc; exact (proj1 (proj1 (forks_bounds spec _ _ _ Htr Hf) q c Hc))).
  rewrite E in Htr. destruct (trace_split spec _ _ _ _ Htr) as [cm [T1 T2]].
  pose proof (trace_fresh spec _ _ _ T1 Hf) as Hfm.
  inversion T2 as [| ? ? c2 ? ? Hs T3]; subst.
  destruct (actor_running spec _ _ _ _ Hs Ha) as [k [Hk Ek]].
  assert (Hlt : (j_jid y < c_next cm)%nat)
    by (rewrite <- Ek; apply (proj2 Hfm); unfold all_jobs; apply in_or_app; left; exact Hk).
  destruct (reach_child _ x y Hr) as [<- | [c1 [Hc1 Hr1]]]; [exfalso; exact (Hne eq_refl) |].
  apply forks_of_iff in Hc1. apply in_app_or in Hc1 as [Hc1 | Hc1].
  - exists (EFork (j_jid x) c1). split; [exact Hc1 | reflexivity].
  - exfalso. destruct (forks_bounds spec _ _ _ T2 Hfm) as [Hb _].
    destruct (Hb _ _ (forks_of_in _ _ _ Hc1)) as [_ [Hge _]].
    destruct (reach_up _ Hup c1 y Hr1) as [<- | Hl]; lia.
Qed.

(** A job and a job it overtook (at its first action) do not run alongside
    each other: what we assume of lock synthesis. *)
Definition over_atomic (es : list event) (B : list (job * config)) : Prop :=
  forall p c x, In (p, c) B -> In x (map fst B) -> In (j_jid x) (c_over c (j_jid p)) ->
    ~ starts_within es (j_jid x) (j_jid p) /\ ~ starts_within es (j_jid p) (j_jid x).

(** Contiguous traces satisfy it. *)
Lemma contiguous_over_atomic : forall es B, contiguous_f es -> over_atomic es B.
Proof.
  intros es B Hc p c x _ _ _. split; intros [Hne [pre [mid [post [e1 [e2 [E [E1 [E2 [_ [e [He Ee]]]]]]]]]]]];
    apply Hne; symmetry; exact (Hc pre mid post _ e1 e2 E E1 E2 e _ He Ee).
Qed.

Section ExecI.
Variable spec : sched_spec.
Variable before : job -> job -> Prop.
Hypothesis before_jid : forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' ->
  before a b -> before a' b'.
Hypothesis dep_same : forall a a' b b', same a a' -> same b b' ->
  sp_dep spec a b = sp_dep spec a' b'.
Hypothesis before_irrefl : forall a, ~ before a a.
Variable G : is_global.
Variable nb : task_id -> ncb.
Hypothesis Hvalid : forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t').
Hypothesis Hstable : forall tx ta tb φax φbx φba,
  sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx -> sp_cond spec tb ta = Some φba ->
  stable3 (nb tx) (nb ta) (nb tb) φax φbx φba.

Theorem trace_pre_run_i : forall cfg es cfg' B j0,
  c_running cfg = [j0] -> c_waiting cfg = [] -> c_over cfg (j_jid j0) = [] ->
  trace spec cfg es cfg' -> terminal cfg' -> ids_fresh cfg ->
  blk_f spec [] cfg es cfg' B -> waits_complete spec before B ->
  let U := trace_jobs cfg es in
  over_atomic es B ->
  (forall pre p c post, B = pre ++ (p, c) :: post ->
     exists es', (exists pre', es = pre' ++ es' /\ ~ acts (j_jid p) pre') /\ first_act es' = Some (j_jid p) /\
       forall a, In a U -> ~ reach (forks_of es) a p -> acts (j_jid a) es' -> j_jid a <> j_jid p ->
         before a p -> WaitsComplete.rel spec a p -> W c p a) ->
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  (forall a b, In a U -> In b U -> indep_s spec a b -> disjoint_fp a b) ->
  (forall x y, In x U -> In y U -> reach (forks_of es) x y -> j_jid x <> j_jid y -> a1_pair x y) ->
  (forall a b, In a U -> In b U -> indep_s spec a b -> comm_sp (c_tasks cfg) a b) ->
  (forall x a c s s', In x U -> In a U -> In c U -> indep_s spec x a -> runs_seq [x] s s' ->
     (cond_s spec a c s -> cond_s spec a c s') /\ (cond_s spec c a s -> cond_s spec c a s')) ->
  (forall j g, In j U -> exists g' K, runs_sp (c_tasks cfg) [j] g g' K) ->
  (forall L, preorder (forks_of es) j0 L -> StronglySorted before L) ->
  exists L, pre_run (c_tasks cfg) j0 (c_gstate cfg) (c_gstate cfg') L.
Proof.
  intros cfg es cfg' B j0 Hr Hw Ho Htr Hterm Hf HB Hwc U Hatom Hwr Hncb Hfp Hanc Hcomm Hpres Htot Hpre.
  set (T := c_tasks cfg).
  assert (Hall : all_jobs cfg = [j0]) by (unfold all_jobs; rewrite Hr, Hw; reflexivity).
  (* The recorded jobs, in first-action order (part 2). *)
  destruct (blk_f_perm spec [] cfg es cfg' B HB Hterm Hf (fun a H => False_ind _ H)) as [Z [HP HZ]].
  rewrite filter_unacted_nil in HP. change (all_jobs cfg ++ forked es) with U in HP.
  assert (HU1 : incl (map fst B) U).
  { intros y Hy. apply (Permutation_in _ (Permutation_sym HP)). apply in_or_app. left. exact Hy. }
  (* program order is total on the jobs *)
  destruct (forks_bounds spec cfg es cfg' Htr Hf) as [Hb1 _].
  destruct (preorder_exists (forks_of es) (c_next cfg')
              (fun p c H => let '(conj a (conj _ b)) := Hb1 p c H in conj a b) j0) as [P HPo].
  pose proof (Hpre P HPo) as HsP.
  pose proof (SS_nodup before P before_irrefl HsP) as HndP.
  assert (HPU : forall x, In x P <-> In x U).
  { intros x. rewrite (preorder_reach _ _ _ HPo x). split.
    - intros Hx. destruct Hx as [| y x _ Hx]; unfold U, trace_jobs; apply in_or_app;
        [left; rewrite Hall; left; reflexivity | right; exact (forks_of_forked _ _ _ Hx)].
    - intros Hx. unfold U, trace_jobs in Hx. rewrite Hall in Hx.
      destruct Hx as [<- | Hx]; [constructor |].
      apply (trace_reach spec cfg es cfg' Htr (forks_of es) j0 (forks_of_in es)); [| exact Hx].
      intros a Ha. unfold jids in Ha. rewrite Hall in Ha. destruct Ha as [<- | []].
      exists j0. split; [constructor | reflexivity]. }
  assert (HndU : NoDup (map j_jid U)) by exact (trace_jobs_nodup spec _ _ _ Htr Hf).
  assert (Htotal : forall x y, In x U -> In y U -> j_jid x <> j_jid y -> before x y \/ before y x).
  { intros x y Hx Hy Hne. apply (SS_total before P); [exact HsP | apply HPU; exact Hx | apply HPU; exact Hy |].
    intros E. apply Hne. rewrite E. reflexivity. }
  assert (HFup0 : forall q c0, In c0 (forks_of es q) -> (q < j_jid c0)%nat)
    by (intros q c0 Hc; exact (proj1 (Hb1 q c0 Hc))).
  assert (HFU : forall q c0, In c0 (forks_of es q) -> In c0 U)
    by (intros q c0 Hc; unfold U, trace_jobs; apply in_or_app; right; exact (forks_of_forked _ _ _ Hc)).
  assert (Hok : over_ok spec cfg).
  { intros j Hj Hne. rewrite Hall in Hj. destruct Hj as [<- | []]. contradiction. }
  (* (S'): a job that starts while another runs is independent of it, or is its descendant.
     Otherwise one of them overtook the other, which runs alongside it ([over_atomic]). *)
  assert (Hstart : forall p c x, In (p, c) B -> In x (map fst B) -> starts_within es (j_jid x) (j_jid p) ->
             indep_s spec x p \/ reach (forks_of es) x p).
  { intros p c x Hpc Hx Hsw.
    assert (HpU : In p U) by exact (HU1 p (in_map fst _ _ Hpc)).
    assert (HxU : In x U) by exact (HU1 x Hx).
    pose proof Hsw as Hsw0.
    destruct Hsw as [Hne [pre [mid [post [e1 [e2 [Ees [E1 [E2 [Hnp Hpm]]]]]]]]]].
    destruct (reach_dec (forks_of es) U HndU HFU HFup0 x p HxU HpU) as [Hrc | Hnr]; [right; exact Hrc |].
    assert (Hrel : WaitsComplete.rel spec x p \/ indep_s spec x p).
    { unfold WaitsComplete.rel, indep_s. destruct (sp_dep spec x p), (sp_dep spec p x); auto. }
    destruct Hrel as [Hrel | Hi]; [exfalso | left; exact Hi].
    assert (Hrel' : WaitsComplete.rel spec p x) by (destruct Hrel; [right | left]; assumption).
    destruct (Htotal x p HxU HpU Hne) as [Hb | Hb].
    - (* x precedes p: p waits for x or overtook it; p runs, so it overtook x *)
      pose proof Hpc as Hpc0. apply in_split in Hpc0 as [preB [postB EB]].
      destruct (Hwr preB p c postB EB) as [es' [[pre' [Ees' Hnp']] [Hfa Hw']]].
      destruct Hpm as [ep [Hep Eep]]. apply in_split in Hep as [m1 [m2 Em]].
      assert (Hx2 : acts (j_jid x) es').
      { exists e2. split; [| exact E2].
        apply (after_first (j_jid p) pre' es' (pre ++ e1 :: m1) ep (m2 ++ e2 :: post) e2);
          [| exact Hnp' | exact Eep | apply in_or_app; right; left; reflexivity].
        rewrite <- Ees', Ees, Em. repeat (rewrite <- app_assoc; simpl). reflexivity. }
      pose proof (Hw' x HxU Hnr Hx2 Hne Hb Hrel) as HW.
      destruct (blk_f_suffix spec _ _ _ _ _ HB Hf Hok preB p c postB EB) as [Hfc [_ [_ [Hp _]]]].
      destruct HW as [[_ [Hov | [w [Hw0 _]]]] | [w [Hw0 _]]];
        [| exact (running_not_waiting c p w Hfc Hp Hw0) | exact (running_not_waiting c p w Hfc Hp Hw0)].
      exact (proj1 (Hatom p c x Hpc Hx Hov) Hsw0).
    - (* p precedes x: at x's first action p had not started, so x overtook p *)
      apply in_map_iff in Hx as [[x0 cx] [Ex0 Hxc]]. simpl in Ex0. subst x0.
      pose proof Hxc as Hxc0. apply in_split in Hxc0 as [preX [postX EX]].
      destruct (Hwr preX x cx postX EX) as [es' [[pre' [Ees' Hnx']] [Hfa Hw']]].
      assert (Hnr' : ~ reach (forks_of es) p x).
      { intros Hr'. apply Hnp. exact (anc_first spec cfg es cfg' p x pre e1 (mid ++ e2 :: post) Htr Hf Ees E1 Hr'
                                       (fun E => Hne (eq_sym E))). }
      assert (Hp2 : acts (j_jid p) es').
      { destruct Hpm as [ep [Hep Eep]]. exists ep. split; [| exact Eep].
        apply (after_first (j_jid x) pre' es' pre e1 (mid ++ e2 :: post) ep);
          [rewrite <- Ees'; exact Ees | exact Hnx' | exact E1 | apply in_or_app; left; exact Hep]. }
      pose proof (Hw' p HpU Hnr' Hp2 (fun E => Hne (eq_sym E)) Hb Hrel') as HW.
      destruct (blk_f_suffix spec _ _ _ _ _ HB Hf Hok preX x cx postX EX) as [Hfc [_ [_ [Hxr _]]]].
      destruct HW as [[_ [Hov | [w [Hw0 _]]]] | [w [Hw0 _]]];
        [| exact (running_not_waiting cx x w Hfc Hxr Hw0) | exact (running_not_waiting cx x w Hfc Hxr Hw0)].
      exact (proj2 (Hatom x cx p Hxc (in_map fst _ _ Hpc) Hov) Hsw0). }
  (* a job that starts while another runs is disjoint from it, or is its descendant *)
  assert (Hdis : forall p p', In p (map fst B) -> In p' (map fst B) -> starts_within es (j_jid p) (j_jid p') ->
            disjoint_fp p p' \/ (reach (forks_of es) p p' /\ a1_pair p p')).
  { intros p p' Hp Hp' Hi. apply in_map_iff in Hp' as [[p0 c'] [E' Hp0]]. simpl in E'. subst p0.
    destruct (Hstart p' c' p Hp0 Hp Hi) as [Hi' | Hrc]; [left | right].
    - exact (Hfp p p' (HU1 p Hp) (HU1 p' (in_map fst _ _ Hp0)) Hi').
    - split; [exact Hrc | exact (Hanc p p' (HU1 p Hp) (HU1 p' (in_map fst _ _ Hp0)) Hrc (proj1 Hi))]. }
  (* The recorded jobs, in first-action order (part 2). *)
  destruct (interleave_inv spec cfg es cfg' B Hterm Hf HB Hdis) as [[K [RK HK]] HE].
  assert (HndB : NoDup (map fst B)).
  { apply (NoDup_map_inv j_jid). rewrite map_map. exact (blk_f_nodup spec _ _ _ _ _ HB). }
  assert (Hnf : forall p t φ, In p (map fst B) -> sp_cond spec (j_tid p) t = Some φ -> head_newjob (j_body p) = None).
  { intros p t φ Hp Ht. apply no_newjob_head.
    exact (ncb_no_newjob _ _ (Hncb p t φ (HU1 p Hp) (or_introl Ht))). }
  assert (HFup : forall q c0, In c0 (forks_of es q) -> (q < j_jid c0)%nat)
    by (intros q c0 Hc; exact (proj1 (proj1 (forks_bounds spec _ _ _ Htr Hf) q c0 Hc))).
  assert (Hfacts : facts before (indep_s spec) (cond_s spec) (map fst B) (c_gstate cfg)).
  { apply facts_build. intros preB p c post cs E Rs.
    destruct (HE preB p c post E)
      as [Ch [Kc [es1 [es2 [RC [FC [Hcur [Ees [Htr2 [Hfa [Hac [Hfc [Htr1 [Hrecs [Hord Hwt]]]]]]]]]]]]]]].
    simpl in FC.
    destruct (blk_f_suffix spec _ _ _ _ _ HB Hf (fun j Hj Hne => Hok j Hj Hne) preB p c post E)
      as [_ [Hokc [[e0 [cfg2 [Hstep0 Ha0]]] [Hp [S' [es' Hsuf]]]]]].
    assert (HpcB : In (p, c) B) by (rewrite E; apply in_or_app; right; left; reflexivity).
    assert (HpU : In p U) by exact (HU1 p (in_map fst _ _ HpcB)).
    assert (Hpc : In p (all_jobs c)) by (unfold all_jobs; apply in_or_app; left; exact Hp).
    assert (Eids : ids_of Ch = map (fun x => j_jid (fst x)) preB).
    { unfold ids_of. rewrite <- (map_map fst j_jid), FC, map_map. reflexivity. }
    assert (HndCh : NoDup (ids_of Ch)).
    { rewrite Eids. pose proof (blk_f_nodup spec _ _ _ _ _ HB) as Hnd. rewrite E, map_app in Hnd.
      exact (NoDup_app_remove_r _ _ Hnd). }
    assert (HpC : ~ In (j_jid p) (ids_of Ch)).
    { pose proof (blk_f_nodup spec _ _ _ _ _ HB) as Hnd. rewrite E, map_app in Hnd. simpl in Hnd.
      apply NoDup_remove_2 in Hnd. intros Hi. apply Hnd. apply in_or_app. left. rewrite <- Eids. exact Hi. }
    assert (HChB : forall p' q', In (p', q') Ch -> exists c', In (p', c') B).
    { intros p' q' Hi. assert (Hm : In p' (map fst preB)) by (rewrite <- FC; exact (in_map fst _ _ Hi)).
      apply in_map_iff in Hm as [[p0 c0] [Ep0 Hm]]. simpl in Ep0. subst p0.
      exists c0. rewrite E. apply in_or_app. left. exact Hm. }
    assert (HChU : forall p' q', In (p', q') Ch -> In p' U).
    { intros p' q' Hi. destruct (HChB p' q' Hi) as [c' Hc']. exact (HU1 p' (in_map fst _ _ Hc')). }
    (* a job before p that acts after p's first action: p starts while it runs *)
    assert (Hsw : forall pi qi, In (pi, qi) Ch -> acts (j_jid pi) es2 -> starts_within es (j_jid pi) (j_jid p)).
    { intros pi qi Hi Ha2.
      assert (Hxp : j_jid pi <> j_jid p) by (intros E'; apply HpC; rewrite <- E'; exact (in_ids_of _ _ _ Hi)).
      destruct (first_act_split _ _ Hfa _ Ha2 Hxp) as [es2a [e [es2b [E2 [Ea [e2 [He2 Ex2]]]]]]].
      destruct (proj1 (Hac (j_jid pi)) (in_ids_of _ _ _ Hi)) as [e1 [He1 Ex1]].
      apply in_split in He1 as [es1a [es1b E1]]. apply in_split in He2 as [es2c [es2d E2']].
      split; [exact Hxp |].
      exists es1a, (es1b ++ es2a ++ e :: es2c), es2d, e1, e2.
      split; [rewrite Ees, E1, E2, E2'; repeat (rewrite <- app_assoc; simpl); reflexivity |].
      split; [exact Ex1 | split; [exact Ex2 | split]].
      - intros Hpa. apply HpC. apply (Hac (j_jid p)). rewrite E1. apply acts_app_l. exact Hpa.
      - exists e. split; [apply in_or_app; right; apply in_or_app; right; left; reflexivity | exact Ea]. }
    (* a job before p that does not act again has finished *)
    assert (Hdn : forall pi qi, In (pi, qi) Ch -> ~ acts (j_jid pi) es2 -> j_body qi = SKIP).
    { intros pi qi Hi Hn. destruct (Hcur pi qi Hi) as [[k [Hk Ek]] | [Hs _]]; [| exact Hs].
      destruct Ek as [Ej [_ [_ [Eb _]]]]. rewrite Eb.
      apply (no_act_skip spec c es2 cfg' Htr2 Hterm k Hk). rewrite <- Ej, (ids_jid _ _ _ _ _ RC pi qi Hi). exact Hn. }
    (* a job of the chain that has a descendant at p's first action has forked: what it still
       writes is written after its first newJob *)
    assert (Hafter : forall pi qi y v, In (pi, qi) Ch -> reach (forks_of es) pi y -> j_jid pi <> j_jid y ->
              (j_jid y < c_next c)%nat -> In v (shwr qi) -> In v (after_wr (j_body pi))).
    { intros pi qi y v Hi Hry Hne Hlt Hwv.
      assert (HFup' : forall q c0, In c0 (forks_of (es1 ++ es2) q) -> (q < j_jid c0)%nat) by (rewrite <- Ees; exact HFup).
      rewrite Ees in Hry.
      destruct (fork_early spec es1 es2 c cfg' pi y Htr2 Hfc HFup' Hry Hne Hlt) as [c1 Hc1].
      apply in_split in Hi as [Ch1 [Ch2 ECh]].
      destruct (chain_forked _ _ _ _ _ _ Ch1 pi qi Ch2 c1 RC HndCh Hrecs ECh Hc1) as [ga [gb [Kp [Rp Hne']]]].
      destruct (prun_after _ _ _ _ _ _ Rp Hne') as [_ Aw].
      unfold shwr in Hwv. apply outside_In in Hwv as [Hwv _]. exact (Aw v Hwv). }
    assert (Hcurlt : forall p' q', In (p', q') Ch -> (j_jid p' < c_next c)%nat).
    { intros p' q' Hi. destruct (Hcur p' q' Hi) as [[k [Hk [Ej _]]] | [_ [_ Hlt]]]; [| exact Hlt].
      rewrite <- (ids_jid _ _ _ _ _ RC p' q' Hi), Ej. exact (proj2 Hfc k Hk). }
    destruct (existsb (fun a => has_act a es2) (ids_of Ch)) eqn:Ex.
    - (* a job before p acts again later: p starts while it runs *)
      apply existsb_exists in Ex as [x [Hx Hxa]]. apply has_act_iff in Hxa.
      unfold ids_of in Hx. apply in_map_iff in Hx as [[px qx] [Epx Hpx]]. simpl in Epx. subst x.
      destruct (HChB px qx Hpx) as [cx Hpxc].
      destruct (c_over c (j_jid p)) as [| o os] eqn:Eov;
        [exact (facts_free spec before p c post (Hwc preB p c post E) Hp Hfc Eov cs) |].
      (* p has overtaken jobs, so its first action is a local step *)
      destruct e0 as [a0 | a0 | a0 | a0 b0 | a0 | a0 ch0]; simpl in Ha0; try discriminate; injection Ha0 as Ha0; subst a0.
      2: { exfalso.
           destruct (Hokc p Hpc ltac:(rewrite Eov; discriminate)) as [t [φ Hφ]].
           pose proof (Hnf p t φ (in_map fst _ _ HpcB) Hφ) as Hn.
           destruct (step_fork _ _ _ _ _ Hstep0) as [k [rest [tid [args [body [tk [P1 [_ [Ek [Hh _]]]]]]]]]].
           assert (k = p).
           { apply (nodup_jid_eq (all_jobs c)); [exact (proj1 Hfc) | | exact Hpc | exact Ek].
             apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity. }
           subst k. rewrite Hn in Hh. discriminate. }
      destruct (local_still_quiet spec _ _ _ Hstep0 Hp Hfc) as [jr1 [jr2 [Erun [Okc Hq]]]].
      assert (Hoth : incl (jr1 ++ jr2 ++ map fst (c_waiting c)) (all_jobs c)).
      { intros y Hy. unfold all_jobs. rewrite Erun. repeat rewrite in_app_iff in *. simpl. tauto. }
      (* every job before p stays clear of what p's re-check reads *)
      assert (Hclear : forall pi qi, In (pi, qi) Ch -> forall φ,
                ((exists j2, In j2 (jr1 ++ jr2 ++ map fst (c_waiting c)) /\ In (j_jid j2) (c_over c (j_jid p)) /\
                   sp_cond spec (j_tid p) (j_tid j2) = Some φ) \/
                 (exists j1 j2, in_closure (c_over c) (c_waiting c) (jr1 ++ jr2 ++ map fst (c_waiting c)) p j1 /\
                   in_closure (c_over c) (c_waiting c) (jr1 ++ jr2 ++ map fst (c_waiting c)) p j2 /\
                   (sp_cond spec (j_tid j1) (j_tid j2) = Some φ \/ sp_cond spec (j_tid j2) (j_tid j1) = Some φ))) ->
                forall v, In v (cfp φ) -> ~ In v (shwr qi)).
      { intros pi qi Hi φ Hφ v Hv Hwv.
        destruct (Hcur pi qi Hi) as [[k [Hk Ek]] | [Hs _]].
        2: { unfold shwr in Hwv. rewrite Hs in Hwv. apply outside_In in Hwv as [[] _]. }
        (* pi's record at c has acted, so it runs, and it is not p *)
        assert (Ejk : j_jid k = j_jid pi)
          by (destruct Ek as [Ej _]; rewrite <- Ej; exact (ids_jid _ _ _ _ _ RC pi qi Hi)).
        assert (Hkr : In k (c_running c)).
        { unfold all_jobs in Hk. apply in_app_or in Hk as [Hk | Hk]; [exact Hk | exfalso].
          apply in_map_iff in Hk as [[k0 w] [Ek0 Hkw]]. simpl in Ek0. subst k0.
          apply (Hwt (k, w) Hkw). simpl. rewrite Ejk. exact (in_ids_of _ _ _ Hi). }
        assert (Hkp : In k (jr1 ++ jr2)).
        { rewrite Erun in Hkr. apply in_app_or in Hkr as [Hkr | [Ekp | Hkr]];
            [apply in_or_app; left; exact Hkr | | apply in_or_app; right; exact Hkr].
          exfalso. apply HpC. rewrite Ekp, Ejk. exact (in_ids_of _ _ _ Hi). }
        assert (Hw2 : In v (shwr k)) by (rewrite <- (proj2 (jeq_fp _ _ Ek)); exact Hwv).
        exact (Hq k Hkp φ Hφ v Hv Hw2). }
      (* the state after the jobs before p, run one at a time, differs from the state at p's
         first action only where those jobs still write *)
      destruct (complete_chain T Ch _ _ Kc RC) as [cs' [Rs' Hag]].
      { intros p0 Hp0 g. rewrite FC in Hp0. apply Htot. apply HU1. rewrite E, map_app. apply in_or_app. left. exact Hp0. }
      { intros Ch1 pi qi Ch2 pj qj Ch3 ECh.
        assert (Hi : In (pi, qi) Ch) by (rewrite ECh; apply in_or_app; right; left; reflexivity).
        assert (Hj : In (pj, qj) Ch) by (rewrite ECh; apply in_or_app; right; right; apply in_or_app; right; left; reflexivity).
        destruct (has_act (j_jid pi) es2) eqn:Ea2.
        2: { apply skip_disj. apply (Hdn pi qi Hi). intros H'. apply has_act_iff in H'. rewrite H' in Ea2. discriminate. }
        apply has_act_iff in Ea2.
        assert (Hne : j_jid pi <> j_jid pj).
        { intros E'. rewrite ECh, ids_of_app in HndCh. simpl in HndCh. apply NoDup_remove_2 in HndCh.
          apply HndCh. apply in_or_app. right. rewrite ids_of_app, E'. apply in_or_app. right. left. reflexivity. }
        destruct (Hord (j_jid pi) (j_jid pj)) as [pre1 [e1 [pre2 [E1 [Ea1 [Hn1 Hp2]]]]]].
        { exists (ids_of Ch1), (ids_of (Ch2 ++ (pj, qj) :: Ch3)).
          split; [rewrite ECh, ids_of_app; reflexivity |].
          rewrite ids_of_app. apply in_or_app. right. left. reflexivity. }
        destruct Ea2 as [e2 [He2 Ee2]]. apply in_split in He2 as [es2a [es2b E2]].
        assert (Hswj : starts_within es (j_jid pi) (j_jid pj)).
        { split; [exact Hne |]. exists pre1, (pre2 ++ es2a), es2b, e1, e2.
          split; [rewrite Ees, E1, E2; repeat (rewrite <- app_assoc; simpl); reflexivity |].
          split; [exact Ea1 | split; [exact Ee2 | split; [exact Hn1 | apply acts_app_l; exact Hp2]]]. }
        destruct (HChB pj qj Hj) as [cj Hpjc]. destruct (HChB pi qi Hi) as [ci Hpic].
        destruct (pruns_in _ _ _ _ _ RC pi qi Hi) as [ga [gb [Kp Rp]]].
        destruct (prun_shape _ _ _ _ _ _ Rp) as [_ [_ [_ [Ff Fw]]]].
        apply disjoint_fp_sym.
        destruct (Hstart pj cj pi Hpjc (in_map fst _ _ Hpic) Hswj) as [Hi' | Hrp].
        - exact (disj_sub pi qi pj Ff Fw (Hfp pi pj (HChU pi qi Hi) (HChU pj qj Hj) Hi')).
        - assert (Hlt : (j_jid pj < c_next c)%nat) by exact (Hcurlt pj qj Hj).
          assert (HFup' : forall q c0, In c0 (forks_of (es1 ++ es2) q) -> (q < j_jid c0)%nat) by (rewrite <- Ees; exact HFup).
          assert (Hr' : reach (forks_of (es1 ++ es2)) pi pj) by (rewrite <- Ees; exact Hrp).
          destruct (fork_early spec es1 es2 c cfg' pi pj Htr2 Hfc HFup' Hr' Hne Hlt) as [c1 Hc1].
          destruct (chain_forked _ _ _ _ _ _ Ch1 pi qi (Ch2 ++ (pj, qj) :: Ch3) c1 RC HndCh Hrecs ECh Hc1)
            as [ga' [gb' [Kp' [Rp' HKp]]]].
          destruct (prun_after _ _ _ _ _ _ Rp' HKp) as [Ar Aw].
          exact (a1_disj pi qi pj Ar Aw (Hanc pi pj (HChU pi qi Hi) (HChU pj qj Hj) Hrp Hne)). }
      rewrite FC in Rs'. rewrite (runs_seq_det _ _ _ _ Rs Rs').
      pose proof (blk_f_nodup spec _ _ _ _ _ Hsuf) as Hnd'. simpl in Hnd'. apply NoDup_cons_iff in Hnd' as [Hpn Hnd'].
      apply (facts_core_s spec before before_jid dep_same cs' p c post jr1 jr2 Hfc Hp Erun); [| exact Hnd' | exact Hpn | | exact (Hwc preB p c post E)].
      + apply (still_ok_transfer spec (c_gstate c) cs' p _ _ _ Okc).
        * intros j2 φ Hj2 Hov2 Hφ l Hl. symmetry. apply Hag. intros pi qi Hi Hwv.
          exact (Hclear pi qi Hi φ (or_introl (ex_intro _ j2 (conj Hj2 (conj Hov2 Hφ)))) (base l) Hl Hwv).
        * intros j1 j2 φ C1 C2 Hφ l Hl. symmetry. apply Hag. intros pi qi Hi Hwv.
          exact (Hclear pi qi Hi φ (or_intror (ex_intro _ j1 (ex_intro _ j2 (conj C1 (conj C2 Hφ))))) (base l) Hl Hwv).
      + intros y c' y0 Hy Hy0 Ey.
        rewrite (blk_f_views spec _ _ _ _ _ Hsuf Hfc y c' (or_intror Hy) y0 Hy0 Ey). apply same_refl.
    - (* every job before p is done: the state at p's first action is that of the jobs before it *)
      assert (Hdone : forall p' q', In (p', q') Ch -> j_body q' = SKIP).
      { intros p' q' Hi. apply (Hdn p' q' Hi). intros Ha.
        assert (Hn : existsb (fun a => has_act a es2) (ids_of Ch) = true).
        { apply existsb_exists. exists (j_jid p'). split; [exact (in_ids_of _ _ _ Hi) | apply has_act_iff; exact Ha]. }
        rewrite Hn in Ex. discriminate. }
      pose proof (runs_sp_seq _ _ _ _ _ (pruns_done _ _ _ _ _ RC Hdone)) as Rc. rewrite FC in Rc.
      rewrite (runs_seq_det _ _ _ _ Rs Rc).
      exact (facts_snapshot_f spec before before_jid dep_same B Hwc [] cfg es cfg' HB Hf Hok Hnf preB p c post E). }
  (* Program order on the recorded jobs. *)
  set (can := filter nonskip P).
  assert (Hcan : Permutation (map fst B) can).
  { apply NoDup_Permutation; [exact HndB | apply NoDup_filter; exact HndP |].
    intros x. unfold can. rewrite filter_In, HPU. split.
    - intros Hx. split; [exact (HU1 x Hx) |].
      pose proof (blk_f_nonskip spec _ _ _ _ _ HB Hf x Hx) as Hn.
      unfold nonskip. destruct (j_body x); [contradiction | reflexivity ..].
    - intros [Hx Hn]. apply (Permutation_in _ HP) in Hx. apply in_app_or in Hx as [Hx | Hx]; [exact Hx |].
      rewrite Forall_forall in HZ. unfold nonskip in Hn. rewrite (HZ x Hx) in Hn. discriminate. }
  (* Sort, keeping the children of each parent. *)
  set (condA := fun b a (σ : astate) => cond_s spec b a (fst σ)).
  assert (TotA : forall l, incl l (map fst B) -> forall σ, exists σ', aruns T l σ σ').
  { intros l Hl. apply aruns_tot. intros j g Hj. apply Htot. apply HU1. apply Hl. exact Hj. }
  destruct (TotA can (fun x Hx => Permutation_in _ (Permutation_sym Hcan) Hx)
              (c_gstate cfg, fun _ => [])) as [σ2 R2].
  assert (E : ((c_gstate cfg', fun p => recs p K) : astate) = σ2).
  { refine (sort_correct_r (aruns T) (aruns_det T) (aruns_nil T) (aruns_app T) (map fst B) before
              (indep_s spec) condA (fun a b H => conj (proj2 H) (proj1 H)) _ _ _ _ _
              (map fst B) (c_gstate cfg, fun _ => []) _ can σ2 (incl_refl _) HndB _ _ Hcan
              (SS_filter _ _ _ HsP) R2).
    - intros a b [g R] [g1 R1] [g2 R2'] Ha Hb Hi [K1 [Q1 E1]] [K2 [Q2 E2]]; simpl in *.
      destruct (Hcomm a b (HU1 a Ha) (HU1 b Hb) Hi _ _ _ _ _ Q1 Q2) as [<- Er]. subst.
      f_equal. extensionality p. rewrite Er. reflexivity.
    - intros x a c σ σ' Hx Ha Hc' Hi R. unfold condA.
      exact (Hpres x a c _ _ (HU1 x Hx) (HU1 a Ha) (HU1 c Hc') Hi (aruns_seq T _ _ _ R)).
    - intros b a [g R] [g1 R1] [g2 R2'] Ha Hb Hcd Q1 Q2. unfold condA in Hcd. simpl in Hcd.
      pose proof (ncb_comm_cond spec G nb Hvalid U Hncb b a g g1 g2 (HU1 a Ha) (HU1 b Hb) Hcd
                    (aruns_seq T _ _ _ Q1) (aruns_seq T _ _ _ Q2)) as Eg. simpl in Eg. subst g2.
      destruct Hcd as [φ [Hφ _]].
      pose proof (ncb_no_newjob _ _ (Hncb a _ _ (HU1 a Ha) (or_intror Hφ))) as Na.
      pose proof (ncb_no_newjob _ _ (Hncb b _ _ (HU1 b Hb) (or_introl Hφ))) as Nb.
      assert (Hn1 : forall j, In j [b; a] -> no_newjob (j_body j) = true)
        by (intros j [<- | [<- | []]]; assumption).
      assert (Hn2 : forall j, In j [a; b] -> no_newjob (j_body j) = true)
        by (intros j [<- | [<- | []]]; assumption).
      destruct Q1 as [K1 [Q1 E1]]. destruct Q2 as [K2 [Q2 E2]]. simpl in *.
      rewrite (runs_sp_nofork _ [b; a] _ _ _ Hn1 Q1) in E1.
      rewrite (runs_sp_nofork _ [a; b] _ _ _ Hn2 Q2) in E2.
      subst. reflexivity.
    - intros x a b σ σ' Hx Ha Hb C1 C2 C3 R. unfold condA in *.
      exact (ncb_stab spec nb Hstable U Hncb x a b _ _ (HU1 x Hx) (HU1 a Ha) (HU1 b Hb) C1 C2 C3
               (aruns_seq T _ _ _ R)).
    - intros j σ Hj. apply TotA. intros y [<- | []]. exact Hj.
    - exact (facts_lift astate state fst (aruns T) runs_seq before (indep_s spec) condA (cond_s spec)
               (fun b a s => iff_refl _) (aruns_seq T) (map fst B) (c_gstate cfg, fun _ => []) Hfacts).
    - exists K. split; [exact RK | reflexivity]. }
  destruct R2 as [Kc [Rc Ec]]. rewrite <- E in Rc, Ec. simpl in Rc, Ec.
  (* The sorted run, with the jobs with nothing to do put back, is the pre-order run. *)
  apply (tree_pre_run T (forks_of es) j0 P HPo) with (K := Kc); [| exact (runs_sp_unfilter _ _ _ _ _ Rc) | | reflexivity].
  - apply nodup_map_inj; [exact HndP |]. intros x y Hx Hy Exy.
    apply (nodup_jid_eq U); [exact (trace_jobs_nodup spec _ _ _ Htr Hf) | apply HPU; exact Hx | apply HPU; exact Hy | exact Exy].
  - intros q Hq. rewrite <- recs_forks. rewrite <- (HK (j_jid q)).
    symmetry. exact (equal_f Ec (j_jid q)).
Qed.

Theorem exec_dfs_sp_i : forall cfg es cfg' B j0 gs kids,
  c_running cfg = [j0] -> c_waiting cfg = [] -> c_over cfg (j_jid j0) = [] ->
  trace spec cfg es cfg' -> terminal cfg' -> ids_fresh cfg ->
  blk_f spec [] cfg es cfg' B -> waits_complete spec before B ->
  let U := trace_jobs cfg es in
  over_atomic es B ->
  (forall pre p c post, B = pre ++ (p, c) :: post ->
     exists es', (exists pre', es = pre' ++ es' /\ ~ acts (j_jid p) pre') /\ first_act es' = Some (j_jid p) /\
       forall a, In a U -> ~ reach (forks_of es) a p -> acts (j_jid a) es' -> j_jid a <> j_jid p ->
         before a p -> WaitsComplete.rel spec a p -> W c p a) ->
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  (forall a b, In a U -> In b U -> indep_s spec a b -> disjoint_fp a b) ->
  (forall x y, In x U -> In y U -> reach (forks_of es) x y -> j_jid x <> j_jid y -> a1_pair x y) ->
  (forall a b, In a U -> In b U -> indep_s spec a b -> comm_sp (c_tasks cfg) a b) ->
  (forall x a c s s', In x U -> In a U -> In c U -> indep_s spec x a -> runs_seq [x] s s' ->
     (cond_s spec a c s -> cond_s spec a c s') /\ (cond_s spec c a s -> cond_s spec c a s')) ->
  (forall j g, In j U -> exists g' K, runs_sp (c_tasks cfg) [j] g g' K) ->
  (forall L, preorder (forks_of es) j0 L -> StronglySorted before L) ->
  forall w, of_task (c_tasks cfg) w j0 -> spawn_ok_all (c_tasks cfg) w ->
  dfs_free (c_tasks cfg) j0 (c_gstate cfg) gs kids ->
  c_gstate cfg' = gs.
Proof.
  intros cfg es cfg' B j0 gs kids Hr Hw Ho Htr Hterm Hf HB Hwc U Hatom Hwr Hncb Hfp Hanc Hcomm Hpres Htot Hpre
    w Hot Hsp Hdff.
  destruct (trace_pre_run_i cfg es cfg' B j0 Hr Hw Ho Htr Hterm Hf HB Hwc Hatom Hwr Hncb Hfp Hanc Hcomm Hpres Htot Hpre)
    as [L R1].
  pose proof (dfs_pre_run _ _ _ _ _ Hdff w Hot Hsp) as R2.
  exact (proj1 (pre_run_unique _ _ _ _ _ _ _ R1 R2)).
Qed.

End ExecI.

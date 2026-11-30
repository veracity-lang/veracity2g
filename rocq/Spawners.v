(** * Jobs Are Created in Program Order

    WaitsComplete.v assumes (H2): a related job of a predecessor task
    waited on at the spawn only, that precedes a spawned job k in program
    order, is created before k.  This file derives (H2) from the shape of
    the task graph, as the implementation ensures it ([order_spawners] and
    [spawners_ok] in exe_pdg.ml):
    - each task has one spawner, a task or the root ([sole]), and
      spawning is acyclic ([rk]);
    - a task's jobs are created in program order when the jobs of its
      spawner run one at a time, in program order: the spawner is
      [serial], waiting at the spawn on the earlier jobs of its own task
      with no condition to overtake them, and its own jobs are created in
      program order ([chain]);
    - for each predecessor u of a task t waited on at the spawn,
      (A) t and u have the same spawner, along a [chain]; or
      (C) u is [above] t (it spawns t's jobs, or those of a task above
          t, along single spawners), and u's jobs are created in program
          order; or
      (B) t is above u, and the root spawns t once ([fork_count]). *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Sorting.Permutation.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Jobs.
Require Import Linearization.
Require Import ProgramOrder.
Require Import Spawns.
Require Import SpawnOrder.
Require Import SpawnExec.
Require Import WaitsComplete.

(* ================================================================= *)
(** * 1. Pre-order of a Tree *)
(* ================================================================= *)

Lemma po_restrict : forall A B C x y, NoDup (map j_jid (A ++ B ++ C)) ->
  In x B -> In y B -> po (A ++ B ++ C) x y -> po B x y.
Proof.
  intros A B C x y Hnd Hx Hy [l1 [l2 [E Hl]]].
  rewrite !map_app in Hnd, E.
  assert (HBC : NoDup (map j_jid B ++ map j_jid C)) by exact (NoDup_app_remove_l _ _ Hnd).
  apply (in_map j_jid) in Hx, Hy. apply in_split in Hx as [b1 [b2 Eb]].
  rewrite Eb in E, Hnd.
  replace (map j_jid A ++ (b1 ++ j_jid x :: b2) ++ map j_jid C)
    with ((map j_jid A ++ b1) ++ j_jid x :: (b2 ++ map j_jid C)) in E, Hnd
    by (rewrite <- !app_assoc; reflexivity).
  destruct (nodup_split_eq _ _ _ _ _ Hnd E) as [_ <-].
  exists b1, b2. split; [exact Eb |].
  apply in_app_or in Hl as [Hl | Hl]; [exact Hl | exfalso].
  exact (nodup_app_disj _ _ _ _ HBC Hy Hl).
Qed.

Lemma po_blocks : forall A Bx M By C x y, In x Bx -> In y By ->
  po (A ++ Bx ++ M ++ By ++ C) x y.
Proof.
  intros A Bx M By C x y Hx Hy.
  apply (in_map j_jid) in Hx. apply in_split in Hx as [b1 [b2 Eb]].
  exists (map j_jid A ++ b1), (b2 ++ map j_jid M ++ map j_jid By ++ map j_jid C).
  rewrite !map_app, Eb, <- !app_assoc. split; [reflexivity |].
  apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. apply in_map. exact Hy.
Qed.

Lemma po_total : forall L x y, In x L -> In y L -> j_jid x <> j_jid y -> po L x y \/ po L y x.
Proof.
  intros L x y Hx Hy Hne.
  apply (in_map j_jid) in Hx, Hy. apply in_split in Hx as [l1 [l2 E]]. rewrite E in Hy.
  apply in_app_or in Hy as [Hy | [Hy | Hy]].
  - right. apply in_split in Hy as [m1 [m2 ->]]. exists m1, (m2 ++ j_jid x :: l2).
    rewrite E, <- app_assoc. split; [reflexivity | apply in_or_app; right; left; reflexivity].
  - congruence.
  - left. exists l1, l2. auto.
Qed.

Lemma Forall2_split : forall (R : job -> list job -> Prop) l1 c l2 subs,
  Forall2 R (l1 ++ c :: l2) subs ->
  exists s1 Lc s2, subs = s1 ++ Lc :: s2 /\ Forall2 R l1 s1 /\ R c Lc /\ Forall2 R l2 s2.
Proof.
  intros R l1 c l2 subs H. apply Forall2_app_inv_l in H as [s1 [s2' [H1 [H2 ->]]]].
  inversion H2 as [| ? Lc ? s2 HR H3]; subst. exists s1, Lc, s2. auto.
Qed.

Lemma Forall2_split_r : forall (R : job -> list job -> Prop) l s1 Lc s2,
  Forall2 R l (s1 ++ Lc :: s2) ->
  exists l1 c l2, l = l1 ++ c :: l2 /\ Forall2 R l1 s1 /\ R c Lc /\ Forall2 R l2 s2.
Proof.
  intros R l s1 Lc s2 H. apply Forall2_app_inv_r in H as [l1 [l2' [H1 [H2 ->]]]].
  inversion H2 as [| c ? l2 ? HR H3]; subst. exists l1, c, l2. auto.
Qed.

Lemma Forall2_in_l : forall (R : job -> list job -> Prop) l subs c,
  Forall2 R l subs -> In c l -> exists Lc, In Lc subs /\ R c Lc.
Proof.
  intros R l subs c H. induction H as [| y L l subs Hy H IH]; intros Hc; [contradiction |].
  destruct Hc as [<- | Hc]; [exists L; split; [left; reflexivity | exact Hy] |].
  destruct (IH Hc) as [Lc [HL HR]]. exists Lc. split; [right; exact HL | exact HR].
Qed.

Section Tree.
Variable F : job_id -> list job.
Hypothesis F_up : forall p c, In c (F p) -> (p < j_jid c)%nat.
Hypothesis F_uniq : forall p q c c', In c (F p) -> In c' (F q) -> j_jid c = j_jid c' -> p = q /\ c = c'.
Hypothesis F_nodup : forall p, NoDup (map j_jid (F p)).

(** [c1] comes before [c2] among the children of [p]. *)
Definition sib_before (p : job) (c1 c2 : job) : Prop :=
  exists l1 l2, F (j_jid p) = l1 ++ c1 :: l2 /\ In c2 l2.

Lemma preorder_root : forall r L, preorder F r L -> exists rest, L = r :: rest.
Proof. intros r L H. inversion H; subst. eexists. reflexivity. Qed.

(** The subtrees of two children are ordered as the children are, and two
    jobs neither of which is below the other are in the subtrees of two
    children of one job. *)
Lemma tree_order : forall r L, preorder F r L ->
  (forall p c1 c2 x y, reach F r p -> sib_before p c1 c2 -> reach F c1 x -> reach F c2 y -> po L x y) /\
  (forall x y, In x L -> In y L -> po L x y -> ~ reach F x y ->
     exists p c1 c2, reach F r p /\ sib_before p c1 c2 /\ reach F c1 x /\ reach F c2 y).
Proof.
  intros r0 L0 H0.
  enough (preorder F r0 L0 /\ _) by exact (proj2 H). revert r0 L0 H0.
  apply (preorder_ind' F (fun r L => preorder F r L /\
    (forall p c1 c2 x y, reach F r p -> sib_before p c1 c2 -> reach F c1 x -> reach F c2 y -> po L x y) /\
    (forall x y, In x L -> In y L -> po L x y -> ~ reach F x y ->
       exists p c1 c2, reach F r p /\ sib_before p c1 c2 /\ reach F c1 x /\ reach F c2 y))).
  intros r subs Hs.
  assert (Hpo : preorder F r (r :: concat subs))
    by (constructor; refine (Forall2_impl _ _ Hs); intros ? ? H; exact (proj1 H)).
  assert (Hnd : NoDup (map j_jid (r :: concat subs))) by exact (preorder_nodup F F_up F_uniq F_nodup _ _ Hpo).
  split; [exact Hpo | split].
  - intros p c1 c2 x y Hp [l1 [l2 [Ef Hc2]]] Hx Hy.
    destruct (reach_child F _ _ Hp) as [<- | [c [Hc Hcp]]].
    + rewrite Ef in Hs. destruct (Forall2_split _ _ _ _ _ Hs) as [s1 [L1 [s2 [-> [_ [[H1 _] H2]]]]]].
      apply in_split in Hc2 as [m1 [m2 ->]].
      destruct (Forall2_split _ _ _ _ _ H2) as [s3 [L2 [s4 [-> [_ [[H3 _] _]]]]]].
      apply (preorder_reach F _ _ H1) in Hx. apply (preorder_reach F _ _ H3) in Hy.
      rewrite concat_app. simpl. rewrite concat_app. simpl.
      change (r :: concat s1 ++ L1 ++ concat s3 ++ L2 ++ concat s4)
        with ((r :: concat s1) ++ L1 ++ concat s3 ++ L2 ++ concat s4).
      exact (po_blocks _ _ _ _ _ x y Hx Hy).
    + destruct (Forall2_in_l _ _ _ _ Hs Hc) as [Lc [HLc [_ [IH _]]]].
      pose proof (IH p c1 c2 x y Hcp (ex_intro _ l1 (ex_intro _ l2 (conj Ef Hc2))) Hx Hy) as Hp'.
      apply in_split in HLc as [s1 [s2 ->]]. rewrite concat_app. simpl.
      change (r :: concat s1 ++ Lc ++ concat s2) with ((r :: concat s1) ++ Lc ++ concat s2).
      apply po_app_l. apply po_app_r. exact Hp'.
  - intros x y Hx Hy Hxy Hnr.
    destruct Hx as [<- | Hx].
    { exfalso. apply Hnr. apply (preorder_reach F _ _ Hpo). exact Hy. }
    apply in_concat in Hx as [Lx [HLx Hx]].
    destruct (Forall2_in_r _ _ _ _ Hs HLx) as [cx [Hcx [Hpx [_ IHx]]]].
    destruct Hy as [<- | Hy].
    { exfalso. apply (po_asym _ x r Hnd Hxy).
      apply (po_reach F r _ Hpo r x (or_introl eq_refl)).
      - apply (preorder_reach F _ _ Hpo). right. apply in_concat. exists Lx. auto.
      - intros E. apply (preorder_reach F _ _ Hpx) in Hx. pose proof (F_up _ _ Hcx).
        destruct (reach_up F F_up _ _ Hx) as [<- | Hl]; lia. }
    apply in_concat in Hy as [Ly [HLy Hy]].
    apply in_split in HLx as [s1 [s2 Es]]. rewrite Es in HLy.
    apply in_app_or in HLy as [HLy | [<- | HLy]].
    + exfalso. apply in_split in HLy as [s3 [s4 ->]].
      assert (Ec : concat subs = concat s3 ++ Ly ++ concat s4 ++ Lx ++ concat s2)
        by (rewrite Es, !concat_app; simpl; rewrite <- !app_assoc; reflexivity).
      rewrite Ec in Hxy, Hnd.
      apply (po_asym _ x y Hnd Hxy).
      change (r :: concat s3 ++ Ly ++ concat s4 ++ Lx ++ concat s2)
        with ((r :: concat s3) ++ Ly ++ concat s4 ++ Lx ++ concat s2).
      exact (po_blocks _ _ _ _ _ y x Hy Hx).
    + assert (Ec : r :: concat subs = (r :: concat s1) ++ Lx ++ concat s2)
        by (rewrite Es, concat_app; reflexivity).
      rewrite Ec in Hxy, Hnd.
      destruct (IHx x y Hx Hy (po_restrict _ _ _ x y Hnd Hx Hy Hxy) Hnr) as [p [c1 [c2 [Hp R]]]].
      exists p, c1, c2. split; [| exact R].
      exact (reach_trans F r cx p (R_child F r r cx (R_self F r) Hcx) Hp).
    + apply in_split in HLy as [s3 [s4 E3]]. rewrite E3 in Es.
      rewrite Es in Hs. destruct (Forall2_split_r _ _ _ _ _ Hs) as [l1 [cx' [l2' [Ef [_ [[Hpx' _] H2]]]]]].
      destruct (Forall2_split_r _ _ _ _ _ H2) as [m1 [cy [m2 [-> [_ [[Hpy _] _]]]]]].
      exists r, cx', cy. split; [constructor |]. split; [exists l1, (m1 ++ cy :: m2); split; [exact Ef | apply in_or_app; right; left; reflexivity] |].
      split; [apply (preorder_reach F _ _ Hpx'); exact Hx | apply (preorder_reach F _ _ Hpy); exact Hy].
Qed.

(** Two jobs neither of which is below the other: every job below the
    first precedes every job below the second. *)
Lemma po_subtrees : forall r L x y x' y', preorder F r L -> In x L -> In y L ->
  po L x y -> ~ reach F x y -> reach F x x' -> reach F y y' -> po L x' y'.
Proof.
  intros r L x y x' y' HL Hx Hy Hxy Hnr Hx' Hy'.
  destruct (tree_order r L HL) as [SB LCA].
  destruct (LCA x y Hx Hy Hxy Hnr) as [p [c1 [c2 [Hp [Hs [H1 H2]]]]]].
  exact (SB p c1 c2 x' y' Hp Hs (reach_trans F _ _ _ H1 Hx') (reach_trans F _ _ _ H2 Hy')).
Qed.

End Tree.

(* ================================================================= *)
(** * 2. Along a Trace *)
(* ================================================================= *)

Section Trace.
Variable spec : sched_spec.

Ltac mem := unfold all_jobs; simpl; rewrite ?map_app, ?in_app_iff; simpl; rewrite ?map_app, ?in_app_iff; tauto.

Lemma trace_split : forall c l1 l2 c', trace spec c (l1 ++ l2) c' ->
  exists cm, trace spec c l1 cm /\ trace spec cm l2 c'.
Proof.
  intros c l1. revert c. induction l1 as [| e l1 IH]; intros c l2 c' H.
  - exists c. split; [constructor | exact H].
  - inversion H as [| ? ? c2 ? ? Hs H']; subst.
    destruct (IH c2 l2 c' H') as [cm [H1 H2]]. exists cm. split; [econstructor; eassumption | exact H2].
Qed.

Lemma trace_cat : forall c1 es1 c2 es2 c3,
  trace spec c1 es1 c2 -> trace spec c2 es2 c3 -> trace spec c1 (es1 ++ es2) c3.
Proof. intros c1 es1 c2 es2 c3 H1 H2. induction H1; simpl; [exact H2 | econstructor; [eassumption | auto]]. Qed.

Lemma trace_fresh : forall c es c', trace spec c es c' -> ids_fresh c -> ids_fresh c'.
Proof.
  intros c es c' H. induction H as [| c e c2 es c3 Hs H IH]; intros Hf; [exact Hf |].
  exact (IH (step_fresh _ _ _ _ Hs Hf)).
Qed.

(** A job that acts was created before the end. *)
Lemma acts_bound : forall c es c', trace spec c es c' -> ids_fresh c ->
  forall q, acts q es -> (q < c_next c')%nat.
Proof.
  intros c es c' H. induction H as [| c e c2 es c3 Hs H IH]; intros Hf q [e' [He Ha]]; [contradiction |].
  destruct He as [-> | He]; [| exact (IH (step_fresh _ _ _ _ Hs Hf) q (ex_intro _ e' (conj He Ha)))].
  destruct (actor_running spec _ _ _ q Hs Ha) as [j [Hj <-]].
  pose proof (proj2 Hf j (in_or_app _ _ _ (or_introl Hj))).
  pose proof (step_next spec _ _ _ Hs). pose proof (trace_next spec _ _ _ H). lia.
Qed.

(** A job that is gone, or not yet created, does not act. *)
Lemma gone_silent : forall c es c', trace spec c es c' -> forall q,
  (q < c_next c)%nat -> ~ In q (jids c) -> ~ acts q es.
Proof. intros c es c' H q Hq Hn Ha. exact (Hn (acts_exists spec _ _ _ H q Ha Hq)). Qed.

(** [step_origin], with the task and the new job's id. *)
Lemma step_origin2 : forall c e c2, config_step spec c e c2 -> forall z2, In z2 (all_jobs c2) ->
  In z2 (all_jobs c) \/
  (exists z, In z (all_jobs c) /\ j_jid z = j_jid z2 /\ j_tid z = j_tid z2 /\
     incl (nj_targets (j_body z2)) (nj_targets (j_body z)) /\ actor e = Some (j_jid z)) \/
  (exists z, In z (all_jobs c) /\ e = EFork (j_jid z) z2 /\ j_jid z2 = c_next c).
Proof.
  intros c e c2 H z2 Hz. destruct H; unfold all_jobs in Hz; simpl in Hz;
    repeat (rewrite map_app in Hz || rewrite in_app_iff in Hz || simpl in Hz).
  - destruct Hz as [[Hz | [<- | Hz]] | Hz]; try (left; mem).
    right; left. exists j. split; [mem | split; [reflexivity | split; [reflexivity | split; [| reflexivity]]]].
    simpl. eapply step_targets; eassumption.
  - left; mem.
  - left; mem.
  - left; mem.
  - left; mem.
  - destruct (head_targets _ _ _ _ H) as [Ht Hi].
    destruct Hz as [[Hz | [<- | Hz]] | [<- | Hz]]; try (left; mem).
    + right; left. exists j. split; [mem | split; [reflexivity | split; [reflexivity | split; [exact Hi | reflexivity]]]].
    + right; right. exists j. split; [mem | split; reflexivity].
Qed.

(** Each job at the end of a trace is a job of the trace ([trace_jobs])
    with its id and task, that can spawn no more than it could. *)
Lemma track : forall c es c', trace spec c es c' -> forall z, In z (all_jobs c') ->
  exists z0, In z0 (trace_jobs c es) /\ j_jid z0 = j_jid z /\ j_tid z0 = j_tid z /\
    incl (nj_targets (j_body z)) (nj_targets (j_body z0)).
Proof.
  intros c es c' H. induction H as [c | c e c2 es c3 Hs H IH]; intros z Hz.
  - exists z. unfold trace_jobs. rewrite app_nil_r. split; [exact Hz | split; [reflexivity | split; [reflexivity | apply incl_refl]]].
  - destruct (IH z Hz) as [z1 [Hz1 [E1 [T1 I1]]]]. unfold trace_jobs in Hz1. apply in_app_or in Hz1 as [Hz1 | Hz1].
    + destruct (step_origin2 _ _ _ Hs z1 Hz1) as [Hc | [[z0 [Hz0 [E0 [T0 [I0 _]]]]] | [z0 [Hz0 [Ee _]]]]].
      * exists z1. split; [apply in_or_app; left; exact Hc | auto].
      * exists z0. split; [apply in_or_app; left; exact Hz0 |].
        split; [congruence | split; [congruence | intros x Hx; exact (I0 x (I1 x Hx))]].
      * exists z1. split; [apply in_or_app; right; subst e; left; reflexivity | auto].
    + exists z1. split; [apply in_or_app; right; destruct e; simpl; try right; exact Hz1 | auto].
Qed.

Lemma not_running : forall c y w j, ids_fresh c -> In (y, w) (c_waiting c) -> In j (c_running c) ->
  j_jid j <> j_jid y.
Proof.
  intros c y w j [Hnd _] Hy Hj E. unfold all_jobs in Hnd. rewrite map_app in Hnd.
  apply (nodup_app_disj _ _ _ (j_jid j) Hnd); [apply in_map; exact Hj |].
  rewrite E. apply in_map. apply (in_map fst) in Hy. exact Hy.
Qed.

(** A waiting job y that waits for job q, and has no condition to
    overtake it, does nothing until q is gone: the trace splits into a
    part where y does not fork and a part where q does not act. *)
Lemma wait_term : forall c es c', trace spec c es c' -> ids_fresh c ->
  forall y w q tx, In (y, w) (c_waiting c) -> In q (ws_jobs w) -> (q < c_next c)%nat ->
  (forall z, In z (all_jobs c) -> j_jid z = q -> j_tid z = tx) ->
  sp_cond spec (j_tid y) tx = None ->
  exists l1 l2, es = l1 ++ l2 /\ (forall k, ~ In (EFork (j_jid y) k) l1) /\ ~ acts q l2.
Proof.
  intros c es c' H. induction H as [c | c e c2 es c3 Hs H IH]; intros Hf y w q tx Hy Hq Hlt Htx Hn.
  { exists [], []. split; [reflexivity | split; [intros k [] | intros [e [[] _]]]]. }
  assert (He : forall k, e <> EFork (j_jid y) k).
  { intros k ->. destruct (actor_running spec _ _ _ (j_jid y) Hs eq_refl) as [j [Hj Ej]].
    exact (not_running c y w j Hf Hy Hj Ej). }
  pose proof (step_next spec _ _ _ Hs) as Hnx.
  destruct (in_dec Nat.eq_dec q (jids c2)) as [Hq2 | Hq2].
  2: { exists [e], es. split; [reflexivity | split].
       - intros k [Ek | []]. exact (He k Ek).
       - exact (gone_silent _ _ _ H q ltac:(lia) Hq2). }
  assert (Htx2 : forall z, In z (all_jobs c2) -> j_jid z = q -> j_tid z = tx).
  { intros z Hz Ez. destruct (step_origin2 _ _ _ Hs z Hz) as [Hc | [[z0 [Hz0 [E0 [T0 _]]]] | [z0 [_ [_ Ec]]]]].
    - exact (Htx z Hc Ez).
    - rewrite <- T0. apply Htx; [exact Hz0 | congruence].
    - lia. }
  assert (Hw2 : exists w2, In (y, w2) (c_waiting c2) /\ In q (ws_jobs w2)).
  { inversion Hs; subst; simpl in *.
    - exists w. auto.
    - exists w. auto.
    - apply in_app_or in Hy as [Hy | [Ey | Hy]].
      + exists w. split; [apply in_or_app; left; exact Hy | exact Hq].
      + injection Ey as -> ->. eexists. split; [apply in_or_app; right; left; reflexivity |].
        simpl. apply in_or_app. right. exact Hq.
      + exists w. split; [apply in_or_app; right; right; exact Hy | exact Hq].
    - apply in_app_or in Hy as [Hy | [Ey | Hy]].
      + exists w. split; [apply in_or_app; left; exact Hy | exact Hq].
      + injection Ey as -> ->. eexists. split; [apply in_or_app; right; left; reflexivity |].
        simpl. match goal with |- In q (remove _ ?d _) => destruct (Nat.eq_dec q d) as [-> | Hne] end.
        * exfalso. match goal with Hd : _ \/ _ |- _ => destruct Hd as [[Hx _] | [j2 [φ [Hj2 [Ej2 [Hc _]]]]]] end.
          -- apply (job_exists_false _ _ Hx). revert Hq2. unfold jids, all_jobs. simpl.
             rewrite !map_app. simpl. rewrite ?map_app. simpl. rewrite ?in_app_iff. simpl. tauto.
          -- rewrite (Htx j2) in Hc; [congruence | | exact Ej2].
             unfold all_jobs. simpl. apply in_app_or in Hj2 as [Hj2 | Hj2]; apply in_or_app; [left; exact Hj2 |].
             right. rewrite map_app in Hj2 |- *. simpl. apply in_app_or in Hj2 as [Hj2 | Hj2]; apply in_or_app; [left | right; right]; exact Hj2.
        * apply in_in_remove; assumption.
      + exists w. split; [apply in_or_app; right; right; exact Hy | exact Hq].
    - apply in_app_or in Hy as [Hy | [Ey | Hy]].
      + exists w. split; [apply in_or_app; left; exact Hy | exact Hq].
      + injection Ey as _ Ew. rewrite <- Ew in Hq. simpl in Hq. contradiction.
      + exists w. split; [apply in_or_app; right; exact Hy | exact Hq].
    - exists w. split; [right; exact Hy | exact Hq]. }
  destruct Hw2 as [w2 [Hy2 Hq2']].
  destruct (IH (step_fresh _ _ _ _ Hs Hf) y w2 q tx Hy2 Hq2' ltac:(lia) Htx2 Hn) as [l1 [l2 [-> [H1 H2]]]].
  exists (e :: l1), l2. split; [reflexivity | split; [| exact H2]].
  intros k [Ek | Hk]; [exact (He k Ek) | exact (H1 k Hk)].
Qed.

(** At a fork, the new job waits for every other job of a predecessor of
    its task. *)
Lemma fork_wait : forall c p k c2, config_step spec c (EFork p k) c2 ->
  j_jid k = c_next c /\ In p (jids c) /\
  forall z tk, In z (all_jobs c) -> j_jid z <> p -> find_task (c_tasks c) (j_tid k) = Some tk ->
  In (j_tid z) (t_preds tk) -> exists w, In (k, w) (c_waiting c2) /\ In (j_jid z) (ws_jobs w).
Proof.
  intros c p k c2 H. inversion H; subst. simpl.
  match goal with Hf : find_task _ _ = Some ?t |- _ => rename Hf into Ht5; rename t into t5 end.
  destruct (find_task_id _ _ _ Ht5) as [Et _].
  split; [reflexivity | split; [unfold jids, all_jobs; simpl; rewrite map_app; apply in_or_app; left; rewrite map_app; apply in_or_app; right; left; reflexivity |]].
  intros z tk Hz Hzp Hft Hp. simpl in Hft. rewrite Et, Ht5 in Hft. injection Hft as <-.
  eexists. split; [left; reflexivity |]. simpl. apply in_map. apply filter_In. split.
  - unfold all_jobs in Hz. simpl in Hz. apply in_app_or in Hz as [Hz | Hz].
    + apply in_app_or in Hz as [Hz | [<- | Hz]]; [mem | congruence | mem].
    + mem.
  - apply existsb_exists. exists (j_tid z). split; [exact Hp | apply Nat.eqb_refl].
Qed.

End Trace.

(* ================================================================= *)
(** * 3. How Often a Job Spawns a Task *)
(* ================================================================= *)

(** An upper bound on the jobs of task [t] that [c] spawns, when it is at
    most 1: a loop that may spawn one counts as 2, for many. *)
Fixpoint fork_count (t : task_id) (c : cmd) : nat :=
  match c with
  | CNewJob u _ => if Nat.eqb u t then 1 else 0
  | CSeq c1 c2 => fork_count t c1 + fork_count t c2
  | CIf _ c1 c2 => Nat.max (fork_count t c1) (fork_count t c2)
  | CWhile _ c1 => if Nat.eqb (fork_count t c1) 0 then 0 else 2
  | CNCB _ _ c1 => fork_count t c1
  | _ => 0
  end.

Lemma fork_count_step : forall t c s c' s', ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ ->
  (fork_count t c <= 1)%nat -> (fork_count t c' <= fork_count t c)%nat.
Proof.
  intros t c s c' s' H.
  induction H as [x a s | a i e s | c1 c1' c2 s s' H IH | c2 s | b c1 c2 s Hb | b c1 c2 s Hb | b c s | lbl ps body s];
    simpl; intros Hc; try lia.
  destruct (Nat.eqb (fork_count t c) 0) eqn:E; [apply Nat.eqb_eq in E; rewrite E; simpl; lia | lia].
Qed.

Lemma fork_count_head : forall t c u args rest, head_newjob c = Some (u, args, rest) ->
  fork_count t c = fork_count t rest + (if Nat.eqb u t then 1 else 0).
Proof.
  intros t. induction c; simpl; intros u args rest H; try discriminate.
  - destruct (head_newjob c1) as [[[u' a'] c1'] |] eqn:E; [| discriminate].
    injection H as <- <- <-. rewrite (IHc1 _ _ _ eq_refl). simpl. lia.
  - injection H as <- <- <-. simpl. lia.
Qed.

Section Count.
Variable spec : sched_spec.

Lemma forks_of_silent : forall es q, ~ acts q es -> forks_of es q = [].
Proof.
  induction es as [| e es IH]; intros q H; [reflexivity |].
  assert (H' : ~ acts q es) by (intros [e' [He Ha]]; apply H; exists e'; split; [right |]; assumption).
  destruct e; simpl; try exact (IH q H').
  destruct (Nat.eqb j q) eqn:E; [| exact (IH q H')].
  exfalso. apply H. exists (EFork j j0). split; [left; reflexivity | simpl; apply Nat.eqb_eq in E; subst; reflexivity].
Qed.

(** A job whose code spawns task [t] at most once spawns at most one
    job of [t]. *)
Lemma count_forks : forall t c es c', trace spec c es c' -> ids_fresh c ->
  forall r, In r (all_jobs c) -> (fork_count t (j_body r) <= 1)%nat ->
  (length (filter (fun k => Nat.eqb (j_tid k) t) (forks_of es (j_jid r))) <= fork_count t (j_body r))%nat.
Proof.
  intros t c es c' H. induction H as [c | c e c2 es c3 Hs H IH]; intros Hf r Hr Hc; [simpl; lia |].
  pose proof (step_fresh _ _ _ _ Hs Hf) as Hf2.
  assert (Hlt : (j_jid r < c_next c2)%nat).
  { pose proof (proj2 Hf r Hr). pose proof (step_next spec _ _ _ Hs). lia. }
  assert (Hjr : forall j, In j (c_running c) -> j_jid j = j_jid r -> j = r).
  { intros j Hj E. apply (nodup_jid_eq (all_jobs c) j r (proj1 Hf)); [apply in_or_app; left; exact Hj | exact Hr | exact E]. }
  destruct (in_dec Nat.eq_dec (j_jid r) (jids c2)) as [Hin | Hout].
  2: { pose proof (forks_of_silent es (j_jid r) (gone_silent spec _ _ _ H _ Hlt Hout)) as Hsil.
       destruct e; simpl; rewrite ?Hsil; simpl; try lia.
       destruct (Nat.eqb j (j_jid r)) eqn:E; [| rewrite ?Hsil; simpl; lia].
       apply Nat.eqb_eq in E. subst j. exfalso. apply Hout.
       destruct (fork_wait spec _ _ _ _ Hs) as [_ [Hp _]].
       destruct (step_shape _ _ _ _ Hs) as [_ [j [j' [rest [_ [P2 [_ [E2 _]]]]]]]].
       unfold jids. apply (Permutation_in _ (Permutation_sym (Permutation_map j_jid P2))).
       left. exact E2. }
  assert (HnT : forall a, e = ETerm a -> j_jid r <> a).
  { intros a -> E. destruct (step_shape _ _ _ _ Hs) as [_ [j [rest [P1 [E2 [Ej _]]]]]].
    pose proof (Permutation_NoDup (Permutation_map j_jid P1) (proj1 Hf)) as Hnd. simpl in Hnd.
    apply NoDup_cons_iff in Hnd as [Hn _]. apply Hn. rewrite Ej, <- E. unfold jids in Hin. rewrite E2 in Hin. exact Hin. }
  assert (Hkeep : actor e <> Some (j_jid r) -> In r (all_jobs c2))
    by (intros Ha; exact (step_keeps_exact spec _ _ _ Hs r Hr Ha HnT)).
  assert (Hsame : actor e <> Some (j_jid r) -> forks_of (e :: es) (j_jid r) = forks_of es (j_jid r)).
  { intros Ha. destruct e; simpl; try reflexivity. destruct (Nat.eqb j (j_jid r)) eqn:E; [| reflexivity].
    apply Nat.eqb_eq in E. subst j. exfalso. exact (Ha eq_refl). }
  destruct (actor e) as [ae |] eqn:Eae; [destruct (Nat.eq_dec ae (j_jid r)) as [-> | Ea'] |].
  3: { assert (Ea : None <> Some (j_jid r)) by discriminate. rewrite (Hsame Ea). exact (IH Hf2 r (Hkeep Ea) Hc). }
  2: { assert (Ea : Some ae <> Some (j_jid r)) by congruence. rewrite (Hsame Ea). exact (IH Hf2 r (Hkeep Ea) Hc). }
  rename Eae into Ea.
  inversion Hs; subst; simpl in Ea; try discriminate; injection Ea as Ea.
  - assert (Er : j = r) by (apply Hjr; [apply in_or_app; right; left; reflexivity | exact Ea]). subst r.
    simpl. match goal with Hst : ⟨ j_body j , _ ⟩ ↝ ⟨ ?b , ?s ⟩ |- _ =>
      pose proof (fork_count_step t _ _ _ _ Hst Hc) as Hle;
      refine (Nat.le_trans _ _ _ (IH Hf2 {| j_jid := j_jid j; j_tid := j_tid j; j_frame := j_frame j; j_lstate := s; j_body := b |} _ _) Hle) end.
    + unfold all_jobs. simpl. apply in_or_app. left. apply in_or_app. right. left. reflexivity.
    + simpl. lia.
  - assert (Er : j = r) by (apply Hjr; [apply in_or_app; right; left; reflexivity | exact Ea]). subst r.
    simpl. rewrite Nat.eqb_refl.
    match goal with Hh : head_newjob (j_body j) = Some (?u, ?a, ?rest) |- _ =>
      pose proof (fork_count_head t _ _ _ _ Hh) as Ec;
      pose proof (IH Hf2 {| j_jid := j_jid j; j_tid := j_tid j; j_frame := j_frame j; j_lstate := j_lstate j; j_body := rest |}) as IH' end.
    simpl in IH'. specialize (IH' ltac:(unfold all_jobs; simpl; apply in_or_app; left; apply in_or_app; right; left; reflexivity) ltac:(lia)).
    match goal with Hf' : find_task _ _ = Some ?tt |- _ => destruct (find_task_id _ _ _ Hf') as [Et _] end.
    simpl. rewrite Et. destruct (Nat.eqb _ t); simpl; lia.
Qed.

End Count.

(* ================================================================= *)
(** * 4. The Task Graph *)
(* ================================================================= *)

(** Every job of task [t] is spawned by a job of task s ([o = Some s]),
    or by the root job r ([o = None]). *)
Definition sole (T : task_list) (r : job) (t : task_id) (o : option task_id) : Prop :=
  (forall s ts, find_task T s = Some ts -> In t (nj_targets (t_body ts)) -> o = Some s) /\
  (In t (nj_targets (j_body r)) -> o = None).

(** The jobs of task s wait, at their spawn, on the earlier jobs of s,
    with no condition to overtake them. *)
Definition serial (spec : sched_spec) (T : task_list) (s : task_id) : Prop :=
  exists ts, find_task T s = Some ts /\ In s (t_preds ts) /\ sp_cond spec s s = None.

(** The jobs of task t are created in program order: t is spawned by the
    root only, or by the jobs of a serial task whose jobs are. *)
Inductive chain (spec : sched_spec) (T : task_list) (r : job) : task_id -> Prop :=
  | ch_root : forall t, sole T r t None -> chain spec T r t
  | ch_step : forall t s, sole T r t (Some s) -> serial spec T s -> chain spec T r s -> chain spec T r t.

(** Task u spawns the jobs of task t, or those of a task above t, each
    task on the way having a single spawner. *)
Inductive above (T : task_list) (r : job) : task_id -> task_id -> Prop :=
  | ab_one : forall t u, sole T r t (Some u) -> above T r t u
  | ab_step : forall t s u, sole T r t (Some s) -> above T r s u -> above T r t u.

(** The conditions on the task graph: spawning is acyclic ([rk]), no job
    spawns a job of the root's task, and for each predecessor u of a task
    t waited on at the spawn, (A), (C) or (B) holds. *)
Definition spawners_ok (spec : sched_spec) (T : task_list) (r : job) (rk : task_id -> nat) : Prop :=
  (forall s ts t, find_task T s = Some ts -> In t (nj_targets (t_body ts)) -> (rk s < rk t)%nat) /\
  (forall t, (In t (nj_targets (j_body r)) \/ exists s ts, find_task T s = Some ts /\ In t (nj_targets (t_body ts))) ->
     t <> j_tid r) /\
  (forall t tk u, find_task T t = Some tk -> In u (t_preds tk) -> ~ In u (sp_later spec t) ->
     (exists o, sole T r t o /\ sole T r u o /\ chain spec T r t) \/
     (above T r t u /\ chain spec T r u) \/
     (above T r u t /\ sole T r t None /\ (fork_count t (j_body r) <= 1)%nat)).

Lemma forked_app_eq : forall l1 l2, forked (l1 ++ l2) = forked l1 ++ forked l2.
Proof. induction l1 as [| e l1 IH]; intros l2; [reflexivity |]. destruct e; simpl; rewrite ?IH; reflexivity. Qed.

Lemma forked_has_parent : forall es k, In k (forked es) -> exists p, In (EFork p k) es.
Proof.
  induction es as [| e es IH]; intros k H; [contradiction |].
  destruct e; simpl in H; try (destruct (IH k H) as [p Hp]; exists p; right; exact Hp).
  destruct H as [<- | H]; [exists j; left; reflexivity |].
  destruct (IH k H) as [p Hp]. exists p. right. exact Hp.
Qed.

Lemma trace_tasks : forall spec c es c', trace spec c es c' -> c_tasks c' = c_tasks c.
Proof.
  intros spec c es c' H. induction H as [| c e c2 es c3 Hs H IH]; [reflexivity |].
  rewrite IH. exact (step_tasks _ _ _ _ Hs).
Qed.

Lemma fork_parent : forall spec c p k c2, config_step spec c (EFork p k) c2 ->
  exists j, In j (all_jobs c) /\ j_jid j = p /\ In (j_tid k) (nj_targets (j_body j)).
Proof.
  intros spec c p k c2 H. inversion H; subst.
  match goal with Hh : head_newjob _ = Some _, Hf : find_task _ _ = Some ?t |- _ =>
    destruct (find_task_id _ _ _ Hf) as [Et _];
    exists j; split; [unfold all_jobs; simpl; apply in_or_app; left; apply in_or_app; right; left; reflexivity |];
    split; [reflexivity |]; simpl; rewrite Et; exact (proj1 (head_targets _ _ _ _ Hh)) end.
Qed.

(** Siblings are spawned in the order of their ids. *)
Lemma forks_sorted : forall spec c es c', trace spec c es c' -> ids_fresh c ->
  forall p l1 a l2 k, forks_of es p = l1 ++ a :: l2 -> In k l2 -> (j_jid a < j_jid k)%nat.
Proof.
  intros spec c es c' H. induction H as [| c e c2 es c3 Hs H IH]; intros Hf p l1 a l2 k E Hk.
  { destruct l1; discriminate. }
  pose proof (step_fresh _ _ _ _ Hs Hf) as Hf2.
  destruct e; simpl in E; try exact (IH Hf2 p l1 a l2 k E Hk).
  destruct (Nat.eqb j p); [| exact (IH Hf2 p l1 a l2 k E Hk)].
  destruct l1 as [| x l1]; simpl in E; injection E as E1 E2; [| exact (IH Hf2 p l1 a l2 k E2 Hk)].
  subst. destruct (fork_wait spec _ _ _ _ Hs) as [Ej _].
  assert (Hn : c_next c2 = S (c_next c)) by (inversion Hs; reflexivity).
  destruct (forks_bounds spec _ _ _ H Hf2) as [Hb _].
  destruct (Hb p k Hk) as [_ [Hl _]]. lia.
Qed.

Section Main.
Variable spec : sched_spec.
Variable cfg0 cfg' : config.
Variable es0 : list event.
Variable j0 : job.
Variable L : list job.
Hypothesis Htr0 : trace spec cfg0 es0 cfg'.
Hypothesis Hf0 : ids_fresh cfg0.
Hypothesis Hall0 : all_jobs cfg0 = [j0].
Hypothesis HL : preorder (forks_of es0) j0 L.

Notation U := (trace_jobs cfg0 es0).
Notation F := (forks_of es0).
Notation T := (c_tasks cfg0).

Variable rk : task_id -> nat.
Hypothesis Hok : spawners_ok spec T j0 rk.

Let Fup := F_up spec cfg0 cfg' es0 Htr0 Hf0.
Let Funiq := F_uniq spec cfg0 cfg' es0 Htr0 Hf0.
Let Fnd := F_nodup spec cfg0 cfg' es0 Htr0 Hf0.
Let Lnd := L_nodup spec cfg0 cfg' es0 j0 L Htr0 Hf0 HL.
Let Ueq := U_eq spec cfg0 cfg' es0 Htr0 Hf0.

Lemma j0_U : In j0 U.
Proof. unfold trace_jobs. rewrite Hall0. left. reflexivity. Qed.

Lemma forked_U : forall z, In z (forked es0) -> In z U.
Proof. intros z H. unfold trace_jobs. apply in_or_app. right. exact H. Qed.

Lemma F_U : forall p c, In c (F p) -> In c U.
Proof. intros p c H. apply forked_U. exact (forks_of_forked _ _ _ H). Qed.

Lemma forked_not_root : forall z, In z (forked es0) -> j_jid z <> j_jid j0.
Proof.
  intros z H E. destruct (forks_bounds spec _ _ _ Htr0 Hf0) as [_ [_ Hb]].
  pose proof (Hb z H). pose proof (proj2 Hf0 j0 ltac:(rewrite Hall0; left; reflexivity)). lia.
Qed.

Lemma U_root : forall z, In z U -> j_jid z = j_jid j0 -> z = j0.
Proof. intros z Hz E. exact (Ueq z j0 Hz j0_U E). Qed.

Lemma U_cases : forall z, In z U -> z = j0 \/ In z (forked es0).
Proof. intros z H. unfold trace_jobs in H. rewrite Hall0 in H. destruct H as [<- | H]; [left | right]; auto. Qed.

Lemma U_body : forall z, In z U -> j_jid z <> j_jid j0 ->
  exists tz, find_task T (j_tid z) = Some tz /\ j_body z = t_body tz.
Proof.
  intros z Hz E. destruct (U_cases z Hz) as [-> | Hf]; [congruence |].
  destruct (forked_job_of spec _ _ _ Htr0 z Hf) as [tz [Ht [Hb _]]]. exists tz. auto.
Qed.

Lemma U_reach : forall z, In z U -> reach F j0 z.
Proof. intros z H. apply (preorder_reach F _ _ HL). exact (U_L spec cfg0 cfg' es0 j0 L Htr0 Hall0 HL z H). Qed.

Lemma U_in_L : forall z, In z U -> In z L.
Proof. exact (U_L spec cfg0 cfg' es0 j0 L Htr0 Hall0 HL). Qed.

Lemma reach_U : forall x y, reach F x y -> In x U -> In y U.
Proof. intros x y H Hx. induction H as [| y' c H IH Hc]; [exact Hx | exact (F_U _ _ Hc)]. Qed.

Lemma po_ne : forall x y, po L x y -> j_jid x <> j_jid y.
Proof. intros x y H E. apply (po_irrefl L x Lnd). exact (po_jid L x x y x eq_refl (eq_sym E) H). Qed.

(** The job that spawned k: a job of the trace that could spawn k's task. *)
Lemma parent : forall p k, In k (F p) ->
  exists z, In z U /\ j_jid z = p /\ In (j_tid k) (nj_targets (j_body z)).
Proof.
  intros p k Hk. apply forks_of_iff in Hk. apply in_split in Hk as [pre [post Ees]].
  pose proof Htr0 as Htr. rewrite Ees in Htr. destruct (trace_split spec _ _ _ _ Htr) as [c1 [H1 H2]].
  inversion H2 as [| ? ? c2 ? ? Hs _].
  destruct (fork_parent spec _ _ _ _ Hs) as [j [Hj [Ej Ht]]].
  destruct (track spec _ _ _ H1 j Hj) as [z0 [Hz0 [Ez [_ Hi]]]].
  exists z0. split; [| split; [congruence | exact (Hi _ Ht)]].
  unfold trace_jobs in Hz0 |- *. rewrite Ees, forked_app_eq.
  apply in_app_or in Hz0 as [Hz0 | Hz0]; apply in_or_app; [left; exact Hz0 | right; apply in_or_app; left; exact Hz0].
Qed.

Lemma parent_task : forall p k o z, In k (F p) -> sole T j0 (j_tid k) o -> In z U -> j_jid z = p ->
  (j_jid z = j_jid j0 /\ o = None) \/ (j_jid z <> j_jid j0 /\ o = Some (j_tid z)).
Proof.
  intros p k o z Hk [Ht Hr] Hz Ez.
  destruct (parent p k Hk) as [z' [Hz' [Ez' Htg]]].
  assert (Ezz : z' = z) by (apply Ueq; auto; congruence). subst z'.
  destruct (Nat.eq_dec (j_jid z) (j_jid j0)) as [E | E].
  - left. split; [exact E |]. apply Hr. rewrite <- (U_root z Hz E). exact Htg.
  - right. split; [exact E |]. destruct (U_body z Hz E) as [tz [Hft Hb]].
    apply (Ht _ tz Hft). rewrite <- Hb. exact Htg.
Qed.

Lemma has_parent : forall k, In k (forked es0) -> exists z, In z U /\ In k (F (j_jid z)).
Proof.
  intros k Hk. destruct (forked_has_parent _ _ Hk) as [p Hp]. apply forks_of_in in Hp.
  destruct (parent p k Hp) as [z [Hz [Ez _]]]. exists z. split; [exact Hz | rewrite Ez; exact Hp].
Qed.

(** A forked job's task is not the root's. *)
Lemma forked_tid : forall k, In k (forked es0) -> j_tid k <> j_tid j0.
Proof.
  intros k Hk. destruct (has_parent k Hk) as [z [Hz Hzk]].
  destruct (parent _ _ Hzk) as [z' [Hz' [Ez' Htg]]].
  destruct Hok as [_ [Hrt _]]. apply Hrt.
  destruct (Nat.eq_dec (j_jid z') (j_jid j0)) as [E | E].
  - left. rewrite <- (U_root z' Hz' E). exact Htg.
  - right. destruct (U_body z' Hz' E) as [tz [Hft Hb]]. exists (j_tid z'), tz. rewrite <- Hb. auto.
Qed.

Lemma U_root_tid : forall z, In z U -> j_tid z = j_tid j0 -> z = j0.
Proof.
  intros z Hz E. destruct (U_cases z Hz) as [-> | Hf]; [reflexivity |].
  exfalso. exact (forked_tid z Hf E).
Qed.

(** Spawning raises the rank of the task. *)
Lemma reach_rank : forall x y, reach F x y -> In x U -> j_jid x <> j_jid j0 -> j_jid x <> j_jid y ->
  (rk (j_tid x) < rk (j_tid y))%nat.
Proof.
  intros x y H Hx Hx0. destruct Hok as [Hrk _].
  induction H as [| y' c H IH Hc]; intros Hne; [congruence |].
  assert (Hy' : In y' U) by exact (reach_U _ _ H Hx).
  destruct (parent _ _ Hc) as [z [Hz [Ez Htg]]].
  assert (Ezy : z = y') by (apply Ueq; auto). subst z.
  assert (Hy0 : j_jid y' <> j_jid j0).
  { destruct (Nat.eq_dec (j_jid x) (j_jid y')) as [E | E]; [congruence |].
    destruct (reach_up F Fup _ _ H) as [-> | Hl]; [congruence |].
    destruct (U_cases x Hx) as [-> | Hf]; [congruence |].
    destruct (U_cases y' Hy') as [-> | Hf']; [| exact (forked_not_root _ Hf')].
    exfalso. pose proof (proj2 Hf0 j0 ltac:(rewrite Hall0; left; reflexivity)).
    destruct (forks_bounds spec _ _ _ Htr0 Hf0) as [_ [_ Hb]]. pose proof (Hb x Hf). lia. }
  destruct (U_body y' Hy' Hy0) as [ty [Hft Hb]].
  pose proof (Hrk _ ty (j_tid c) Hft ltac:(rewrite <- Hb; exact Htg)).
  destruct (Nat.eq_dec (j_jid x) (j_jid y')) as [E | E].
  - rewrite (Ueq x y' Hx Hy' E). exact H0.
  - specialize (IH E). lia.
Qed.

(** Two siblings are in the order of their ids. *)
Lemma sib_order : forall p a k, In a (F p) -> In k (F p) -> j_jid a <> j_jid k -> po L a k ->
  (j_jid a < j_jid k)%nat.
Proof.
  intros p a k Ha Hk Hne Hpo.
  destruct (parent p a Ha) as [z [Hz [Ez _]]]. subst p.
  apply in_split in Ha as [l1 [l2 E]]. rewrite E in Hk.
  apply in_app_or in Hk as [Hk | [<- | Hk]]; [| congruence | exact (forks_sorted spec _ _ _ Htr0 Hf0 _ _ _ _ _ E Hk)].
  exfalso. apply in_split in Hk as [m1 [m2 ->]].
  destruct (tree_order F Fup Funiq Fnd j0 L HL) as [SB _].
  apply (po_asym L a k Lnd Hpo).
  apply (SB z k a k a (U_reach z Hz)); [| constructor | constructor].
  exists m1, (m2 ++ a :: l2). split; [rewrite E, <- app_assoc; reflexivity | apply in_or_app; right; left; reflexivity].
Qed.

(** If the trace splits into a part where job qy does not fork and one
    where job qx does not act, qx's children precede qy's. *)
Lemma split_order : forall A B qx qy cx cy, es0 = A ++ B -> ~ acts qx B ->
  (forall k, ~ In (EFork qy k) A) -> In cx (F qx) -> In cy (F qy) -> (j_jid cx < j_jid cy)%nat.
Proof.
  intros A B qx qy cx cy Ees Hx Hy Hcx Hcy.
  apply forks_of_iff in Hcx, Hcy. pose proof Htr0 as Htr. rewrite Ees in Hcx, Hcy, Htr.
  destruct (trace_split spec _ _ _ _ Htr) as [cm [H1 H2]].
  apply in_app_or in Hcx as [Hcx | Hcx]; [| exfalso; apply Hx; exists (EFork qx cx); auto].
  apply in_app_or in Hcy as [Hcy | Hcy]; [exfalso; exact (Hy cy Hcy) |].
  destruct (forks_bounds spec _ _ _ H1 Hf0) as [Hb1 _].
  destruct (Hb1 qx cx (forks_of_in _ _ _ Hcx)) as [_ [_ Hl1]].
  destruct (forks_bounds spec _ _ _ H2 (trace_fresh spec _ _ _ H1 Hf0)) as [_ [_ Hb2]].
  pose proof (Hb2 cy (fork_in_forked _ _ _ Hcy)). lia.
Qed.

(** In a configuration reached along the trace, a job has the task it
    had when created. *)
Lemma rec_tid : forall l l2 c z x, es0 = l ++ l2 -> trace spec cfg0 l c -> In z (all_jobs c) ->
  In x U -> j_jid z = j_jid x -> j_tid z = j_tid x.
Proof.
  intros l l2 c z x Ees H Hz Hx E.
  destruct (track spec _ _ _ H z Hz) as [z0 [Hz0 [E0 [T0 _]]]].
  assert (Hz0U : In z0 U).
  { unfold trace_jobs in Hz0 |- *. rewrite Ees, forked_app_eq.
    apply in_app_or in Hz0 as [Hz0 | Hz0]; apply in_or_app; [left; exact Hz0 | right; apply in_or_app; left; exact Hz0]. }
  rewrite <- T0. f_equal. apply Ueq; [exact Hz0U | exact Hx | congruence].
Qed.

(** The jobs of task s are created in program order, and their children
    too, one job after another. *)
Definition cr (s : task_id) : Prop :=
  forall x y, In x U -> In y U -> j_tid x = s -> j_tid y = s -> po L x y -> (j_jid x < j_jid y)%nat.

Definition ord (s : task_id) : Prop :=
  forall x y cx cy, In x U -> In y U -> j_tid x = s -> j_tid y = s -> po L x y ->
  In cx (F (j_jid x)) -> In cy (F (j_jid y)) -> (j_jid cx < j_jid cy)%nat.

Lemma not_root_of_tid : forall x y s, In x U -> In y U -> j_tid x = s -> j_tid y = s -> po L x y ->
  j_jid x <> j_jid j0 /\ j_jid y <> j_jid j0.
Proof.
  intros x y s Hx Hy Ex Ey Hpo.
  assert (Hs : s <> j_tid j0).
  { intros ->. rewrite (U_root_tid x Hx Ex), (U_root_tid y Hy Ey) in Hpo. exact (po_ne _ _ Hpo eq_refl). }
  split; intros E; apply Hs; [rewrite <- Ex, (U_root x Hx E) | rewrite <- Ey, (U_root y Hy E)]; reflexivity.
Qed.

(** A serial task whose jobs are created in program order runs them one
    after another: y waits at its spawn for x, which then exists, until x
    is gone. *)
Lemma ord_of_cr : forall s, serial spec T s -> cr s -> ord s.
Proof.
  intros s [ts [Hts [Hself Hcond]]] Hcr x y cx cy Hx Hy Ex Ey Hpo Hcx Hcy.
  pose proof (Hcr x y Hx Hy Ex Ey Hpo) as Hlt.
  destruct (not_root_of_tid x y s Hx Hy Ex Ey Hpo) as [Hx0 Hy0].
  destruct (U_cases y Hy) as [-> | Hyf]; [congruence |].
  destruct (forked_has_parent _ _ Hyf) as [py Hpy].
  pose proof Hpy as Hpy'. apply in_split in Hpy' as [pre [post Ees]].
  pose proof Htr0 as Htr. rewrite Ees in Htr. destruct (trace_split spec _ _ _ _ Htr) as [c1 [H1 H2]].
  inversion H2 as [| ? ? c2 ? ? Hs Hpost].
  pose proof (trace_fresh spec _ _ _ H1 Hf0) as Hf1.
  destruct (fork_wait spec _ _ _ _ Hs) as [Eyn [Hpy1 Hw]].
  (* y does not act before its fork *)
  assert (HyA : forall k, ~ In (EFork (j_jid y) k) pre).
  { intros k Hk. assert (Ha : acts (j_jid y) pre) by (exists (EFork (j_jid y) k); auto).
    pose proof (acts_bound spec _ _ _ H1 Hf0 _ Ha). lia. }
  assert (Hpyx : py <> j_jid x).
  { intros E. apply forks_of_in in Hpy. rewrite E in Hpy.
    assert (Hr : reach F x y) by exact (R_child F x x y (R_self F x) Hpy).
    pose proof (reach_rank x y Hr Hx Hx0 (po_ne _ _ Hpo)) as Hrr. rewrite Ex, Ey in Hrr. lia. }
  destruct (in_dec Nat.eq_dec (j_jid x) (jids c1)) as [Hin | Hout].
  - (* x exists at y's fork: y waits for it *)
    unfold jids in Hin. apply in_map_iff in Hin as [xr [Exr Hxr]].
    assert (Htxr : j_tid xr = s) by (rewrite <- Ex; exact (rec_tid _ _ _ _ _ Ees H1 Hxr Hx Exr)).
    rewrite (trace_tasks spec _ _ _ H1) in Hw.
    destruct (Hw xr ts Hxr ltac:(congruence) ltac:(rewrite Ey; exact Hts) ltac:(rewrite Htxr; exact Hself))
      as [w [Hyw Hxw]].
    assert (Htr2 : trace spec cfg0 (pre ++ [EFork py y]) c2).
    { apply (trace_cat spec _ _ _ _ _ H1). econstructor; [exact Hs | constructor]. }
    assert (Hn2 : c_next c2 = S (c_next c1)) by (inversion Hs; reflexivity).
    assert (Ees2 : es0 = (pre ++ [EFork py y]) ++ post) by (rewrite Ees, <- app_assoc; reflexivity).
    destruct (wait_term spec _ _ _ Hpost (step_fresh _ _ _ _ Hs Hf1) y w (j_jid xr) s Hyw Hxw
                ltac:(lia)
                ltac:(intros z Hz Ez; rewrite <- Ex; apply (rec_tid _ post _ _ _ Ees2 Htr2 Hz Hx); congruence)
                ltac:(rewrite Ey; exact Hcond))
      as [l1 [l2 [-> [Hl1 Hl2]]]].
    apply (split_order (pre ++ EFork py y :: l1) l2 (j_jid x) (j_jid y) cx cy); try assumption.
    + rewrite Ees, <- app_assoc. reflexivity.
    + rewrite <- Exr. exact Hl2.
    + intros k Hk. apply in_app_or in Hk as [Hk | [Ek | Hk]]; [exact (HyA k Hk) | | exact (Hl1 k Hk)].
      injection Ek as E1 _. rewrite E1 in Hpy1.
      unfold jids in Hpy1. apply in_map_iff in Hpy1 as [z [Ez Hz]]. pose proof (proj2 Hf1 z Hz). lia.
  - (* x is gone already *)
    apply (split_order pre (EFork py y :: post) (j_jid x) (j_jid y) cx cy Ees); try assumption.
    exact (gone_silent spec _ _ _ H2 (j_jid x) ltac:(lia) Hout).
Qed.

Lemma cr_chain : forall s, chain spec T j0 s -> cr s.
Proof.
  intros s Hc. induction Hc as [s Hso | s s' Hso Hser Hc' IH].
  all: intros x y Hx Hy Ex Ey Hpo.
  all: destruct (not_root_of_tid x y s Hx Hy Ex Ey Hpo) as [Hx0 Hy0].
  all: destruct (U_cases x Hx) as [E | Hxf]; [rewrite E in Hx0; congruence |].
  all: destruct (U_cases y Hy) as [E | Hyf]; [rewrite E in Hy0; congruence |].
  all: destruct (has_parent x Hxf) as [zx [Hzx Hpx]]; destruct (has_parent y Hyf) as [zy [Hzy Hpy]].
  - destruct (parent_task _ x None zx Hpx ltac:(rewrite Ex; exact Hso) Hzx eq_refl) as [[Ex1 _] | [_ Hd]]; [| discriminate].
    destruct (parent_task _ y None zy Hpy ltac:(rewrite Ey; exact Hso) Hzy eq_refl) as [[Ey1 _] | [_ Hd]]; [| discriminate].
    rewrite Ex1 in Hpx. rewrite Ey1 in Hpy.
    exact (sib_order _ x y Hpx Hpy (po_ne _ _ Hpo) Hpo).
  - destruct (parent_task _ x (Some s') zx Hpx ltac:(rewrite Ex; exact Hso) Hzx eq_refl) as [[_ Hd] | [Hzx0 Ezx]]; [discriminate |].
    destruct (parent_task _ y (Some s') zy Hpy ltac:(rewrite Ey; exact Hso) Hzy eq_refl) as [[_ Hd] | [Hzy0 Ezy]]; [discriminate |].
    injection Ezx as Ezx. injection Ezy as Ezy.
    destruct (Nat.eq_dec (j_jid zx) (j_jid zy)) as [E | E].
    + rewrite E in Hpx. exact (sib_order _ x y Hpx Hpy (po_ne _ _ Hpo) Hpo).
    + assert (Hnr : forall a b, In a U -> j_jid a <> j_jid j0 -> j_tid a = s' -> j_tid b = s' ->
                      j_jid a <> j_jid b -> ~ reach F a b).
      { intros a b Ha Ha0 Ea Eb Hab Hr. pose proof (reach_rank a b Hr Ha Ha0 Hab) as Hrr. rewrite Ea, Eb in Hrr. lia. }
      assert (Hpo' : po L zx zy).
      { destruct (po_total L zx zy (U_in_L _ Hzx) (U_in_L _ Hzy) E) as [P | P]; [exact P |].
        exfalso. apply (po_asym L x y Lnd Hpo).
        apply (po_subtrees F Fup Funiq Fnd j0 L zy zx y x HL (U_in_L _ Hzy) (U_in_L _ Hzx) P
                 (Hnr zy zx Hzy Hzy0 (eq_sym Ezy) (eq_sym Ezx) (fun E' => E (eq_sym E')))).
        - exact (R_child F zy zy y (R_self F zy) Hpy).
        - exact (R_child F zx zx x (R_self F zx) Hpx). }
      exact (ord_of_cr s' Hser IH zx zy x y Hzx Hzy (eq_sym Ezx) (eq_sym Ezy) Hpo' Hpx Hpy).
Qed.

(** A job of a task below u has an ancestor of task u. *)
Lemma above_anc : forall t u, above T j0 t u -> forall k, In k (forked es0) -> j_tid k = t ->
  exists z, In z U /\ j_jid z <> j_jid j0 /\ j_tid z = u /\ reach F z k /\ (j_jid z < j_jid k)%nat.
Proof.
  intros t u H. induction H as [t u Hs | t s u Hs H IH]; intros k Hk Ek;
    destruct (has_parent k Hk) as [zk [Hzk Hpk]];
    destruct (parent_task _ k _ zk Hpk ltac:(rewrite Ek; exact Hs) Hzk eq_refl) as [[_ Hd] | [Hzk0 Ez]];
    try discriminate; injection Ez as Ez.
  - exists zk. split; [exact Hzk | split; [exact Hzk0 | split; [congruence |]]].
    split; [exact (R_child F zk zk k (R_self F zk) Hpk) | exact (Fup _ _ Hpk)].
  - destruct (U_cases zk Hzk) as [E | Hzkf]; [rewrite E in Hzk0; congruence |].
    destruct (IH zk Hzkf (eq_sym Ez)) as [z [Hz [Hz0 [Et [Hr Hl]]]]].
    exists z. split; [exact Hz | split; [exact Hz0 | split; [exact Et |]]].
    split; [exact (R_child F z zk k Hr Hpk) | pose proof (Fup _ _ Hpk); lia].
Qed.

(** (H2), from the shape of the task graph. *)
Theorem created_in_order : forall a k tk, In a U -> In k (forked es0) -> po L a k ->
  find_task T (j_tid k) = Some tk -> In (j_tid a) (t_preds tk) -> ~ In (j_tid a) (sp_later spec (j_tid k)) ->
  (j_jid a < j_jid k)%nat.
Proof.
  intros a k tk Ha Hk Hpo Htk Hu Hl.
  pose proof (po_ne _ _ Hpo) as Hne.
  assert (Hk0 : j_jid k <> j_jid j0) by exact (forked_not_root k Hk).
  destruct (has_parent k Hk) as [zk [Hzk Hpk]].
  destruct (Nat.eq_dec (j_jid a) (j_jid j0)) as [Ea0 | Ha0].
  { (* the root precedes every job *)
    rewrite (U_root a Ha Ea0). destruct (reach_up F Fup _ _ (U_reach k (forked_U k Hk))) as [E | Hlt]; [| exact Hlt].
    exfalso. apply Hk0. rewrite <- E. reflexivity. }
  destruct (U_cases a Ha) as [E | Haf]; [rewrite E in Ha0; congruence |].
  destruct (has_parent a Haf) as [za [Hza Hpa]].
  assert (Hpk' : reach F zk k) by exact (R_child F zk zk k (R_self F zk) Hpk).
  assert (Hpa' : reach F za a) by exact (R_child F za za a (R_self F za) Hpa).
  (* two jobs of one task, other than the root, are not below each other *)
  assert (Hnr : forall x y, In x U -> j_jid x <> j_jid j0 -> j_tid x = j_tid y -> j_jid x <> j_jid y -> ~ reach F x y).
  { intros x y Hx Hx0 Et Exy Hr. pose proof (reach_rank x y Hr Hx Hx0 Exy) as Hrr. rewrite Et in Hrr. lia. }
  destruct Hok as [_ [_ Hsp]].
  destruct (Hsp (j_tid k) tk (j_tid a) Htk Hu Hl) as [[o [Ht [Hu' Hch]]] | [[Ht Hch] | [Hu' [Ht Hc1]]]].
  - (* (A): the same spawner *)
    destruct (parent_task _ k o zk Hpk Ht Hzk eq_refl) as [[Ezk ->] | [Hzk0 ->]].
    + destruct (parent_task _ a None za Hpa Hu' Hza eq_refl) as [[Eza _] | [_ Hd]]; [| discriminate].
      rewrite Ezk in Hpk. rewrite Eza in Hpa. exact (sib_order _ a k Hpa Hpk Hne Hpo).
    + destruct (parent_task _ a _ za Hpa Hu' Hza eq_refl) as [[_ Hd] | [Hza0 Ez]]; [discriminate |].
      injection Ez as Ez.
      destruct (Nat.eq_dec (j_jid za) (j_jid zk)) as [E | E].
      { rewrite E in Hpa. exact (sib_order _ a k Hpa Hpk Hne Hpo). }
      assert (Hpo' : po L za zk).
      { destruct (po_total L za zk (U_in_L _ Hza) (U_in_L _ Hzk) E) as [P | P]; [exact P |].
        exfalso. apply (po_asym L a k Lnd Hpo).
        exact (po_subtrees F Fup Funiq Fnd j0 L zk za k a HL (U_in_L _ Hzk) (U_in_L _ Hza) P
                 (Hnr zk za Hzk Hzk0 Ez (fun E' => E (eq_sym E'))) Hpk' Hpa'). }
      inversion Hch as [? Hso | ? s' Hso Hser Hc' Et].
      * destruct (parent_task _ k None zk Hpk Hso Hzk eq_refl) as [[E' _] | [_ Hd]]; [congruence | discriminate].
      * destruct (parent_task _ k (Some s') zk Hpk Hso Hzk eq_refl) as [[E' _] | [_ Es]]; [congruence |].
        injection Es as Es.
        exact (ord_of_cr _ Hser (cr_chain _ Hc') za zk a k Hza Hzk ltac:(congruence) ltac:(congruence) Hpo' Hpa Hpk).
  - (* (C): the predecessor is above the task *)
    destruct (above_anc _ _ Ht k Hk eq_refl) as [z [Hz [Hz0 [Ez [Hzr Hzk_k]]]]].
    destruct (Nat.eq_dec (j_jid a) (j_jid z)) as [E | E]; [lia |].
    destruct (po_total L a z (U_in_L _ Ha) (U_in_L _ Hz) E) as [P | P].
    + pose proof (cr_chain _ Hch a z Ha Hz eq_refl Ez P). lia.
    + exfalso. apply (po_asym L a k Lnd Hpo).
      exact (po_subtrees F Fup Funiq Fnd j0 L z a k a HL (U_in_L _ Hz) (U_in_L _ Ha) P
               (Hnr z a Hz Hz0 Ez (fun E' => E (eq_sym E'))) Hzr (R_self F a)).
  - (* (B): the task is above the predecessor, and the root spawns it once *)
    destruct (parent_task _ k None zk Hpk Ht Hzk eq_refl) as [[Ezk _] | [_ Hd]]; [| discriminate].
    destruct (above_anc _ _ Hu' a Haf eq_refl) as [w [Hw [Hw0 [Ez [Hwr _]]]]].
    destruct (U_cases w Hw) as [E | Hwf]; [rewrite E in Hw0; congruence |].
    destruct (has_parent w Hwf) as [zz [Hzz Hpz]].
    destruct (parent_task _ w None zz Hpz ltac:(rewrite Ez; exact Ht) Hzz eq_refl) as [[Ezz _] | [_ Hd]]; [| discriminate].
    rewrite Ezz in Hpz. rewrite Ezk in Hpk.
    pose proof (count_forks spec (j_tid k) _ _ _ Htr0 Hf0 j0 ltac:(rewrite Hall0; left; reflexivity) Hc1) as Hcnt.
    assert (Hin : forall z, In z (F (j_jid j0)) -> j_tid z = j_tid k ->
                  In z (filter (fun z => Nat.eqb (j_tid z) (j_tid k)) (F (j_jid j0))))
      by (intros z Hz Et; apply filter_In; split; [exact Hz | rewrite Et; apply Nat.eqb_refl]).
    assert (Ezk' : w = k).
    { pose proof (Hin w Hpz Ez) as I1. pose proof (Hin k Hpk eq_refl) as I2.
      destruct (filter _ _) as [| z1 [| z2 l]]; [contradiction | | simpl in Hcnt; lia].
      destruct I1 as [<- | []]. destruct I2 as [<- | []]. reflexivity. }
    subst w. exfalso. apply (po_asym L a k Lnd Hpo).
    exact (po_reach F j0 L HL k a (U_in_L _ (forked_U k Hk)) Hwr (fun E => Hne (eq_sym E))).
Qed.

End Main.

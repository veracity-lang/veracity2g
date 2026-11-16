(** * Completeness of the Wait Sets

    [waits_complete] holds of every execution whose program order is the
    pre-order of its fork tree, given two facts about the dependence
    analysis (Sec. 5):
    - (H1) if a job a precedes a job y in program order, the two are
      related, and a is not an ancestor of y, then a's task is a
      predecessor of y's task, waited on at the spawn ([t_preds]) or
      later ([sp_later]);
    - (H2) a job of a predecessor waited on only at the spawn, that
      precedes y and is related to it, is created before y.
    Spawners.v derives (H2) from the shape of the task graph, which the
    implementation's [order_spawners] and [spawners_ok] provide. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Sorting.Permutation.
From Stdlib Require Import Sorting.Sorted.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Jobs.
Require Import Linearization.
Require Import Stability.
Require Import Overtake.
Require Import Canonical.
Require Import ProgramOrder.
Require Import Spawns.
Require Import SpawnOrder.
Require Import SpawnExec.

(* ================================================================= *)
(** * 1. What a Job May Still Spawn *)
(* ================================================================= *)

Lemma step_targets : forall c s c' s', ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ -> incl (nj_targets c') (nj_targets c).
Proof.
  intros c s c' s' H. induction H; simpl; intros z Hz; simpl in *; try contradiction;
    repeat rewrite in_app_iff in *; firstorder.
Qed.

Lemma head_targets : forall c t args rest, head_newjob c = Some (t, args, rest) ->
  In t (nj_targets c) /\ incl (nj_targets rest) (nj_targets c).
Proof.
  induction c; simpl; intros t args rest H; try discriminate.
  - destruct (head_newjob c1) as [[[t' a'] c1'] |] eqn:E; [| discriminate].
    injection H as <- <- <-. destruct (IHc1 _ _ _ eq_refl) as [Ht Hi].
    split; [apply in_or_app; left; exact Ht |].
    intros x Hx. simpl in Hx. apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left; exact (Hi x Hx) | right; exact Hx].
  - injection H as <- <- <-. split; [left; reflexivity | intros x []].
Qed.

Lemma may_spawn_incl : forall T c c' t, incl (nj_targets c') (nj_targets c) ->
  may_spawn T c' t -> may_spawn T c t.
Proof.
  intros T c c' t Hi H. inversion H; subst.
  - apply MS_dir. apply Hi. assumption.
  - eapply MS_tr; [apply Hi; eassumption | eassumption | assumption].
Qed.

(* ================================================================= *)
(** * 2. The Fork Tree *)
(* ================================================================= *)

Lemma forks_of_iff : forall es q c, In c (forks_of es q) <-> In (EFork q c) es.
Proof.
  intros es q c. split; [| apply forks_of_in].
  induction es as [| e es IH]; simpl; [intros [] |].
  destruct e; try (intros H; right; exact (IH H)).
  destruct (Nat.eqb j q) eqn:E; [| intros H; right; exact (IH H)].
  apply Nat.eqb_eq in E. subst j. intros [<- | H]; [left; reflexivity | right; exact (IH H)].
Qed.

(** Each forked job has one parent. *)
Lemma fork_unique : forall es p q c c', NoDup (map j_jid (forked es)) ->
  In (EFork p c) es -> In (EFork q c') es -> j_jid c = j_jid c' -> p = q /\ c = c'.
Proof.
  induction es as [| e es IH]; intros p q c c' Hnd H1 H2 E; [contradiction |].
  destruct e; simpl in Hnd;
    try (destruct H1 as [H1 | H1]; [discriminate |]; destruct H2 as [H2 | H2]; [discriminate |];
         exact (IH p q c c' Hnd H1 H2 E)).
  apply NoDup_cons_iff in Hnd as [Hn Hnd].
  assert (Hin : forall p' c'', In (EFork p' c'') es -> j_jid c'' <> j_jid j0).
  { intros p' c'' H Ec. apply Hn. rewrite <- Ec. apply in_map.
    clear -H. induction es as [| e es IH]; [contradiction |].
    destruct H as [-> | H]; [left; reflexivity |]. destruct e; simpl; auto. }
  destruct H1 as [H1 | H1]; destruct H2 as [H2 | H2].
  - injection H1 as <- <-. injection H2 as <- <-. auto.
  - injection H1 as <- <-. exfalso. exact (Hin _ _ H2 (eq_sym E)).
  - injection H2 as <- <-. exfalso. exact (Hin _ _ H1 E).
  - exact (IH p q c c' Hnd H1 H2 E).
Qed.

Section Tree.
Variable F : job_id -> list job.
Hypothesis F_up : forall p c, In c (F p) -> (p < j_jid c)%nat.
Hypothesis F_uniq : forall p q c c', In c (F p) -> In c' (F q) -> j_jid c = j_jid c' -> p = q /\ c = c'.
Hypothesis F_nodup : forall p, NoDup (map j_jid (F p)).

Lemma reach_child : forall a x, reach F a x -> a = x \/ exists c, In c (F (j_jid a)) /\ reach F c x.
Proof.
  intros a x H. induction H as [| y x H IH Hx]; [left; reflexivity |].
  right. destruct IH as [<- | [c [Hc Hr]]].
  - exists x. split; [exact Hx | constructor].
  - exists c. split; [exact Hc | exact (R_child F c y x Hr Hx)].
Qed.

Lemma reach_up : forall a x, reach F a x -> a = x \/ (j_jid a < j_jid x)%nat.
Proof.
  intros a x H. induction H as [| y x H IH Hx]; [left; reflexivity |].
  right. pose proof (F_up _ _ Hx). destruct IH as [<- | IH]; lia.
Qed.

(** A node below [a] other than [a] is below one of [a]'s children. *)
(** Subtrees of two children with different ids share no id. *)
Lemma subtrees_disjoint : forall n c1 c2 x1 x2, (j_jid x1 < n)%nat ->
  j_jid c1 <> j_jid c2 ->
  (exists r, In c1 (F r) /\ In c2 (F r)) ->
  reach F c1 x1 -> reach F c2 x2 -> j_jid x1 <> j_jid x2.
Proof.
  induction n as [| n IH]; intros c1 c2 x1 x2 Hn Hne [r [H1 H2]] R1 R2 E; [lia |].
  inversion R1 as [E1 | y1 x1' R1' Hx1 Ex1]; inversion R2 as [E2 | y2 x2' R2' Hx2 Ex2]; subst.
  - exact (Hne E).
  - (* x1 = c1, a child of r; x2 is a child of y2, below c2 *)
    destruct (F_uniq _ _ _ _ H1 Hx2 E) as [Er _].
    pose proof (F_up _ _ H2). destruct (reach_up _ _ R2') as [<- | Hl]; lia.
  - destruct (F_uniq _ _ _ _ Hx1 H2 E) as [Er _].
    pose proof (F_up _ _ H1). destruct (reach_up _ _ R1') as [<- | Hl]; lia.
  - destruct (F_uniq _ _ _ _ Hx1 Hx2 E) as [Ey _].
    pose proof (F_up _ _ Hx1).
    exact (IH c1 c2 y1 y2 ltac:(lia) Hne (ex_intro _ r (conj H1 H2)) R1' R2' Ey).
Qed.

Lemma preorder_nodup : forall j L, preorder F j L -> NoDup (map j_jid L).
Proof.
  intros j0 L0 H0.
  enough (preorder F j0 L0 /\ NoDup (map j_jid L0)) by tauto. revert j0 L0 H0.
  apply (preorder_ind' F (fun j L => preorder F j L /\ NoDup (map j_jid L))).
  intros r subs Hs.
  split; [constructor; refine (Forall2_impl _ _ Hs); intros ? ? H; exact (proj1 H) |].
  simpl. constructor.
  - intros Hin. apply in_map_iff in Hin as [x [Ex Hx]].
    apply in_concat in Hx as [L0 [HL Hx]]. destruct (Forall2_in_r _ _ _ _ Hs HL) as [c [Hc [Hpo _]]].
    apply (preorder_reach F _ _ Hpo) in Hx. pose proof (F_up _ _ Hc).
    destruct (reach_up _ _ Hx) as [<- | Hl]; lia.
  - assert (G : forall cs subs, Forall2 (fun j L => preorder F j L /\ NoDup (map j_jid L)) cs subs ->
                incl cs (F (j_jid r)) -> NoDup (map j_jid cs) -> NoDup (map j_jid (concat subs))).
    { clear Hs. induction 1 as [| c L cs subs0 [Hpo Hnd] Hs' IHs]; intros Hi Hndc; [constructor |].
      simpl. rewrite map_app. apply NoDup_app; [exact Hnd | |].
      - apply IHs; [intros z Hz; apply Hi; right; exact Hz | inversion Hndc; assumption].
      - intros i Hi1 Hi2. apply in_map_iff in Hi1 as [x1 [E1 Hx1]]. apply in_map_iff in Hi2 as [x2 [E2 Hx2]].
        apply in_concat in Hx2 as [L2 [HL2 Hx2]]. destruct (Forall2_in_r _ _ _ _ Hs' HL2) as [c2 [Hc2 [Hpo2 _]]].
        apply (preorder_reach F _ _ Hpo) in Hx1. apply (preorder_reach F _ _ Hpo2) in Hx2.
        assert (Hne : j_jid c <> j_jid c2).
        { inversion Hndc as [| ? ? Hn _]; subst. intros E. apply Hn. rewrite E. apply in_map. exact Hc2. }
        apply (subtrees_disjoint (S (j_jid x1)) c c2 x1 x2 ltac:(lia) Hne
                 (ex_intro _ (j_jid r) (conj (Hi c (or_introl eq_refl)) (Hi c2 (or_intror Hc2)))) Hx1 Hx2).
        congruence. }
    apply (G (F (j_jid r))); [exact Hs | apply incl_refl | apply F_nodup].
Qed.

(** Program order: position in the pre-order list, by id. *)
Definition po (L : list job) (a b : job) : Prop :=
  exists l1 l2, map j_jid L = l1 ++ j_jid a :: l2 /\ In (j_jid b) l2.

Lemma nodup_split_eq : forall (l1 l2 m1 m2 : list nat) x, NoDup (l1 ++ x :: l2) ->
  l1 ++ x :: l2 = m1 ++ x :: m2 -> l1 = m1 /\ l2 = m2.
Proof.
  induction l1 as [| y l1 IH]; intros l2 m1 m2 x Hnd E; destruct m1 as [| z m1]; simpl in *.
  - inversion E. auto.
  - inversion E; subst. exfalso. inversion Hnd; subst.
    match goal with H : ~ In _ _ |- _ => apply H end. apply in_or_app. right. left. reflexivity.
  - inversion E; subst. exfalso. inversion Hnd; subst.
    match goal with H : ~ In _ _ |- _ => apply H end. apply in_or_app. right. left. reflexivity.
  - inversion E as [[Ey E']]; subst. inversion Hnd; subst.
    destruct (IH l2 m1 m2 x ltac:(assumption) E') as [-> ->]. auto.
Qed.

Lemma po_asym : forall L a b, NoDup (map j_jid L) -> po L a b -> po L b a -> False.
Proof.
  intros L a b Hnd [l1 [l2 [E1 H1]]] [m1 [m2 [E2 H2]]].
  apply in_split in H1 as [u1 [u2 ->]].
  rewrite E1 in Hnd, E2.
  replace (l1 ++ j_jid a :: u1 ++ j_jid b :: u2) with ((l1 ++ j_jid a :: u1) ++ j_jid b :: u2) in Hnd, E2
    by (rewrite <- app_assoc; reflexivity).
  destruct (nodup_split_eq _ _ _ _ _ Hnd E2) as [<- <-].
  apply (nodup_app_disj _ _ _ (j_jid a) Hnd); [apply in_or_app; right; left; reflexivity | right; exact H2].
Qed.

Lemma po_irrefl : forall L a, NoDup (map j_jid L) -> ~ po L a a.
Proof. intros L a Hnd H. exact (po_asym L a a Hnd H H). Qed.

Lemma po_app_l : forall L1 L2 a b, po L2 a b -> po (L1 ++ L2) a b.
Proof.
  intros L1 L2 a b [l1 [l2 [E H]]]. exists (map j_jid L1 ++ l1), l2.
  rewrite map_app, E, app_assoc. split; [reflexivity | exact H].
Qed.

Lemma po_app_r : forall L1 L2 a b, po L1 a b -> po (L1 ++ L2) a b.
Proof.
  intros L1 L2 a b [l1 [l2 [E H]]]. exists l1, (l2 ++ map j_jid L2).
  rewrite map_app, E, <- app_assoc. split; [reflexivity | apply in_or_app; left; exact H].
Qed.

(** An ancestor precedes its descendants. *)
Lemma po_reach : forall r L, preorder F r L ->
  forall y a, In y L -> reach F y a -> j_jid y <> j_jid a -> po L y a.
Proof.
  intros r0 L0 H0.
  enough (preorder F r0 L0 /\ forall y a, In y L0 -> reach F y a -> j_jid y <> j_jid a -> po L0 y a)
    by tauto. revert r0 L0 H0.
  apply (preorder_ind' F (fun r L => preorder F r L /\
           forall y a, In y L -> reach F y a -> j_jid y <> j_jid a -> po L y a)).
  intros r subs Hs.
  assert (Hpo : preorder F r (r :: concat subs))
    by (constructor; refine (Forall2_impl _ _ Hs); intros ? ? H; exact (proj1 H)).
  split; [exact Hpo |].
  intros y a [<- | Hy] Hr Hne.
  - exists [], (map j_jid (concat subs)). split; [reflexivity |].
    apply (preorder_reach F _ _ Hpo) in Hr. destruct Hr as [Ea | Ha]; [congruence |].
    apply in_map. exact Ha.
  - apply in_concat in Hy as [L1 [HL1 Hy]].
    destruct (Forall2_in_r _ _ _ _ Hs HL1) as [c [_ [_ IH]]].
    pose proof (IH y a Hy Hr Hne) as Hp.
    apply in_split in HL1 as [s1 [s2 ->]]. rewrite concat_app. simpl.
    change (r :: concat s1 ++ L1 ++ concat s2) with ((r :: concat s1) ++ L1 ++ concat s2).
    apply po_app_l. apply po_app_r. exact Hp.
Qed.

End Tree.

(* ================================================================= *)
(** * 3. Along a Trace *)
(* ================================================================= *)

Section Trace.
Variable spec : sched_spec.

Lemma step_jids : forall c e c2, config_step spec c e c2 ->
  forall q, In q (jids c2) -> In q (jids c) \/ q = c_next c.
Proof.
  intros c e c2 H q Hq. unfold jids in *. destruct (step_shape _ _ _ _ H) as [_ Sh].
  apply in_map_iff in Hq as [x [<- Hx]].
  destruct e as [b | b | b | b d | b | b k].
  - destruct Sh as [j [j' [rest [P1 [P2 [E1 [E2 _]]]]]]].
    apply (Permutation_in _ P2) in Hx as [<- | Hx]; left; apply in_map_iff;
      [exists j; split; [congruence | apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity] |
       exists x; split; [reflexivity | apply (Permutation_in _ (Permutation_sym P1)); right; exact Hx]].
  - destruct Sh as [j [rest [P1 [E _]]]]. rewrite E in Hx. left. apply in_map.
    apply (Permutation_in _ (Permutation_sym P1)). right. exact Hx.
  - destruct Sh as [P _]. left. apply in_map. apply (Permutation_in _ (Permutation_sym P)). exact Hx.
  - destruct Sh as [P _]. left. apply in_map. apply (Permutation_in _ (Permutation_sym P)). exact Hx.
  - destruct Sh as [P _]. left. apply in_map. apply (Permutation_in _ (Permutation_sym P)). exact Hx.
  - destruct Sh as [j [j' [rest [P1 [P2 [E1 [E2 [_ [Ek _]]]]]]]]].
    apply (Permutation_in _ P2) in Hx as [<- | [<- | Hx]].
    + left. apply in_map_iff. exists j. split; [congruence | apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity].
    + right. exact Ek.
    + left. apply in_map. apply (Permutation_in _ (Permutation_sym P1)). right. exact Hx.
Qed.

(** A job that acts later and was created already exists now. *)
Lemma acts_exists : forall c es c', trace spec c es c' ->
  forall q, acts q es -> (q < c_next c)%nat -> In q (jids c).
Proof.
  intros c es c' H. induction H as [c | c e c2 es c3 Hs H IH]; intros q [e' [He Ha]] Hq; [contradiction |].
  destruct He as [-> | He].
  - destruct (actor_running spec _ _ _ q Hs Ha) as [j [Hj Ej]].
    unfold jids. rewrite <- Ej. apply in_map. apply in_or_app. left. exact Hj.
  - assert (Hn : (c_next c <= c_next c2)%nat).
    { destruct (step_shape _ _ _ _ Hs) as [_ Sh].
      destruct e; [destruct Sh as [? [? [? [_ [_ [_ [_ [_ [_ [_ [_ En]]]]]]]]]]]
                  | destruct Sh as [? [? [_ [_ [_ [_ [_ En]]]]]]]
                  | destruct Sh as [_ [_ En]] | destruct Sh as [_ [_ En]] | destruct Sh as [_ [_ En]]
                  | destruct Sh as [? [? [? [_ [_ [_ [_ [_ [_ [_ En]]]]]]]]]]]; lia. }
    destruct (step_jids _ _ _ Hs q (IH q (ex_intro _ e' (conj He Ha)) ltac:(lia))) as [Hq' | ->];
      [exact Hq' | lia].
Qed.

(** Where each job after a step comes from: unchanged, the job that
    stepped (whose code can only lose newJobs), or the job just forked. *)
Ltac mem := unfold all_jobs; simpl; rewrite ?map_app, ?in_app_iff; simpl; rewrite ?map_app, ?in_app_iff; tauto.

Lemma step_origin : forall c e c2, config_step spec c e c2 -> forall z2, In z2 (all_jobs c2) ->
  In z2 (all_jobs c) \/
  (exists z, In z (all_jobs c) /\ j_jid z = j_jid z2 /\ j_tid z = j_tid z2 /\
     incl (nj_targets (j_body z2)) (nj_targets (j_body z)) /\ actor e = Some (j_jid z)) \/
  (exists z t, In z (all_jobs c) /\ e = EFork (j_jid z) z2 /\ find_task (c_tasks c) (j_tid z2) = Some t /\
     j_body z2 = t_body t /\ In (j_tid z2) (nj_targets (j_body z))).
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
    + right; right. exists j, t. split; [mem |].
      destruct (find_task_id _ _ _ H0) as [Et _]. simpl. rewrite Et.
      split; [reflexivity | split; [exact H0 | split; [reflexivity | exact Ht]]].
Qed.

Lemma reach_jid : forall F z z' a, reach F z a -> j_jid z' = j_jid z -> a = z \/ reach F z' a.
Proof.
  intros F z z' a H E. induction H as [| y x H IH Hx]; [left; reflexivity |].
  right. destruct IH as [-> | IH].
  - apply (R_child F z' z' x (R_self F z')). rewrite E. exact Hx.
  - exact (R_child F z' y x IH Hx).
Qed.

(** A job created later descends from a job that exists now and may
    spawn a job of its task. *)
Lemma created_by : forall F c es c', trace spec c es c' -> ids_fresh c ->
  (forall q k, In (EFork q k) es -> In k (F q)) ->
  forall a, In a (forked es) ->
  exists z, In z (all_jobs c) /\ reach F z a /\ may_spawn (c_tasks c) (j_body z) (j_tid a).
Proof.
  intros F c es c' H. induction H as [c | c e c2 es c3 Hs H IH]; intros Hf HF a Ha; [contradiction |].
  assert (Hfa : forall a, In a (forked es) -> (j_jid a >= c_next c2)%nat).
  { intros a' Ha'. destruct (forks_bounds spec _ _ _ H (step_fresh _ _ _ _ Hs Hf)) as [_ [_ Hb]].
    exact (Hb a' Ha'). }
  assert (HT : c_tasks c2 = c_tasks c) by exact (proj1 (step_shape _ _ _ _ Hs)).
  assert (Hold : In a (forked es) -> exists z, In z (all_jobs c) /\ reach F z a /\
                   may_spawn (c_tasks c) (j_body z) (j_tid a)).
  { intros Ha'. destruct (IH (step_fresh _ _ _ _ Hs Hf) (fun q k Hq => HF q k (or_intror Hq)) a Ha')
      as [z2 [Hz2 [Hr2 Hm2]]]. rewrite HT in Hm2.
    pose proof (Hfa a Ha') as Hge.
    assert (Hlt2 : (j_jid z2 < c_next c2)%nat) by (apply (proj2 (step_fresh _ _ _ _ Hs Hf)); exact Hz2).
    destruct (step_origin _ _ _ Hs z2 Hz2) as [Hz | [[z [Hz [Ez [_ [Hi _]]]]] | [z [t [Hz [Ee [Hft [Hb Ht]]]]]]]].
    - exists z2. auto.
    - exists z. split; [exact Hz |]. split.
      + destruct (reach_jid F z2 z a Hr2 Ez) as [-> | Hr]; [lia | exact Hr].
      + exact (may_spawn_incl _ _ _ _ Hi Hm2).
    - exists z. split; [exact Hz |]. split.
      + apply (reach_trans F z z2 a); [| exact Hr2].
        apply (R_child F z z z2 (R_self F z)). apply HF. left. exact Ee.
      + rewrite Hb in Hm2. exact (MS_tr _ _ _ _ _ Ht Hft Hm2). }
  destruct e; simpl in Ha; try exact (Hold Ha).
  destruct Ha as [<- | Ha]; [| exact (Hold Ha)].
  inversion Hs; subst. simpl.
  match goal with Hh : head_newjob (j_body ?p) = Some _, Hf : find_task _ _ = Some ?t |- _ =>
    exists p; split; [mem |];
    split; [apply (R_child F p p _ (R_self F p)); apply HF; left; reflexivity |];
    apply MS_dir; destruct (find_task_id _ _ _ Hf) as [Et _]; simpl; rewrite Et;
    exact (proj1 (head_targets _ _ _ _ Hh)) end.
Qed.

End Trace.

(* ================================================================= *)
(** * 4. The Invariant *)
(* ================================================================= *)

Lemma waiting_unique : forall c y y' w w', ids_fresh c ->
  In (y, w) (c_waiting c) -> In (y', w') (c_waiting c) -> j_jid y = j_jid y' -> y = y' /\ w = w'.
Proof.
  intros c y y' w w' [Hnd _] H1 H2 E. unfold all_jobs in Hnd. rewrite map_app in Hnd.
  apply NoDup_app_remove_l in Hnd. rewrite map_map in Hnd.
  assert (G : forall l : list (job * wset), NoDup (map (fun x => j_jid (fst x)) l) ->
            In (y, w) l -> In (y', w') l -> (y, w) = (y', w')).
  { induction l as [| [z v] l IH]; intros Hn A B; [contradiction |]. simpl in Hn.
    apply NoDup_cons_iff in Hn as [Hn Hn'].
    destruct A as [A | A]; destruct B as [B | B]; try congruence.
    - exfalso. apply Hn. injection A as <- <-. rewrite E. apply in_map_iff. exists (y', w'). auto.
    - exfalso. apply Hn. injection B as <- <-. rewrite <- E. apply in_map_iff. exists (y, w). auto.
    - exact (IH Hn' A B). }
  pose proof (G _ Hnd H1 H2) as Ep. injection Ep as -> ->. auto.
Qed.

Section Inv.
Variable spec : sched_spec.
Variable cfg0 cfg' : config.
Variable es0 : list event.
Variable j0 : job.
Variable L : list job.

Definition rel (a y : job) : Prop := sp_dep spec a y = true \/ sp_dep spec y a = true.

(** y waits for a: a exists and y overtook it or waits for it, or y
    still waits for a's task. *)
Definition W (c : config) (y a : job) : Prop :=
  (In (j_jid a) (jids c) /\
   (In (j_jid a) (c_over c (j_jid y)) \/ exists w, In (y, w) (c_waiting c) /\ In (j_jid a) (ws_jobs w))) \/
  (exists w, In (y, w) (c_waiting c) /\ In (j_tid a) (ws_tasks w)).

(** At a configuration [c], after the jobs [S] have acted and before the
    events [es]: every job y that has not acted waits for every related
    job a that precedes it, is not its ancestor and acts later, whether a
    has acted already or not. *)
Definition INV (S : list job_id) (c : config) (es : list event) : Prop :=
  forall y a, In y (all_jobs c) -> ~ In (j_jid y) S ->
  In a (trace_jobs cfg0 es0) -> ~ reach (forks_of es0) a y -> acts (j_jid a) es -> j_jid a <> j_jid y ->
  po L a y -> rel a y -> W c y a.

(** What else holds along the way. *)
Definition SIDE (S : list job_id) (c : config) (es : list event) : Prop :=
  ids_fresh c /\ c_tasks c = c_tasks cfg0 /\
  (exists pre, es0 = pre ++ es /\ forall q, acts q pre -> In q S) /\
  (forall y, In y (all_jobs c) -> ~ In (j_jid y) S -> In y (trace_jobs cfg0 es0)) /\
  (forall q k, In (EFork q k) es0 -> In q S \/ In (EFork q k) es) /\
  (forall y, In y (all_jobs c) -> exists y0, In y0 (trace_jobs cfg0 es0) /\ j_jid y0 = j_jid y /\ j_tid y0 = j_tid y).

Lemma fork_in_forked : forall es q k, In (EFork q k) es -> In k (forked es).
Proof.
  induction es as [| e es IH]; intros q k H; [contradiction |].
  destruct H as [-> | H]; [left; reflexivity |]. destruct e; simpl; try right; exact (IH q k H).
Qed.

Lemma side_step : forall S S' c e c2 es, SIDE S c (e :: es) ->
  config_step spec c e c2 -> (forall q, actor e = Some q -> In q S') -> incl S S' ->
  SIDE S' c2 es.
Proof.
  intros S S' c e c2 es [Hf [HT [[pre [Epre Hpa]] [Hu [Hk Htd]]]]] Hs Ha Hi.
  split; [exact (step_fresh _ _ _ _ Hs Hf) |].
  split; [rewrite (proj1 (step_shape _ _ _ _ Hs)); exact HT |].
  split; [exists (pre ++ [e]); split; [rewrite Epre, <- app_assoc; reflexivity |] |].
  { intros q [e' [He' Ea]]. apply in_app_or in He' as [He' | [<- | []]].
    - apply Hi. apply Hpa. exists e'. split; assumption.
    - exact (Ha q Ea). }
  split.
  - intros y Hy Hyu. destruct (step_origin spec _ _ _ Hs y Hy) as [Hyc | [[z [_ [Ez [_ [_ Ae]]]]] | [z [t [_ [Ee _]]]]]].
    + apply Hu; [exact Hyc | intros H; exact (Hyu (Hi _ H))].
    + exfalso. apply Hyu. rewrite <- Ez. exact (Ha _ Ae).
    + unfold trace_jobs. apply in_or_app. right. apply (fork_in_forked _ (j_jid z)).
      rewrite Epre, <- Ee. apply in_or_app. right. left. reflexivity.
  - split.
    + intros q k Hq. destruct (Hk q k Hq) as [HS | [He | Hes]].
      * left. exact (Hi _ HS).
      * left. apply Ha. rewrite He. reflexivity.
      * right. exact Hes.
    + intros y Hy. destruct (step_origin spec _ _ _ Hs y Hy) as [Hyc | [[z [Hz [Ez [Tz _]]]] | [z [t [_ [Ee _]]]]]].
      * exact (Htd y Hyc).
      * destruct (Htd z Hz) as [y0 [Hy0 [E0 T0]]]. exists y0. split; [exact Hy0 | split; congruence].
      * exists y. split; [| split; reflexivity]. unfold trace_jobs. apply in_or_app. right.
        apply (fork_in_forked _ (j_jid z)). rewrite Epre, <- Ee. apply in_or_app. right. left. reflexivity.
Qed.

Lemma step_next : forall c e c2, config_step spec c e c2 -> (c_next c <= c_next c2)%nat.
Proof. intros c e c2 H. destruct H; simpl; lia. Qed.

(** A job that exists and acts later still exists after a step. *)
Lemma exists_persist : forall c e c2 es q, config_step spec c e c2 -> trace spec c2 es cfg' -> ids_fresh c ->
  In q (jids c) -> acts q es -> In q (jids c2).
Proof.
  intros c e c2 es q Hs Htr Hf Hq Ha. apply (acts_exists spec _ _ _ Htr q Ha).
  pose proof (step_next _ _ _ Hs). unfold jids in Hq. apply in_map_iff in Hq as [x [<- Hx]].
  pose proof (proj2 Hf x Hx). lia.
Qed.

(** A job that acts later and does not exist yet is forked later. *)
Lemma created_later : forall c es c3, trace spec c es c3 -> forall q, acts q es -> ~ In q (jids c) ->
  exists k, In k (forked es) /\ j_jid k = q.
Proof.
  intros c es c3 H. induction H as [c | c e c2 es c3 Hs H IH]; intros q [e' [He Ha]] Hn; [contradiction |].
  destruct He as [-> | He].
  - exfalso. destruct (actor_running spec _ _ _ q Hs Ha) as [j [Hj Ej]]. apply Hn. unfold jids.
    rewrite <- Ej. apply in_map. apply in_or_app. left. exact Hj.
  - destruct (in_dec Nat.eq_dec q (jids c2)) as [Hq | Hq].
    + unfold jids in Hq. apply in_map_iff in Hq as [z2 [<- Hz2]].
      destruct (step_origin spec _ _ _ Hs z2 Hz2) as [Hz | [[z [Hz [Ez _]]] | [z [t [_ [Ee _]]]]]].
      * exfalso. apply Hn. apply in_map. exact Hz.
      * exfalso. apply Hn. rewrite <- Ez. apply in_map. exact Hz.
      * exists z2. split; [rewrite Ee; left; reflexivity | reflexivity].
    + destruct (IH q (ex_intro _ e' (conj He Ha)) Hq) as [k [Hk Ek]].
      exists k. split; [destruct e; simpl; try right; exact Hk | exact Ek].
Qed.

Lemma forked_app : forall l1 l2 k, In k (forked l2) -> In k (forked (l1 ++ l2)).
Proof.
  induction l1 as [| e l1 IH]; intros l2 k H; [exact H |]. destruct e; simpl; try right; exact (IH _ _ H).
Qed.

Lemma job_exists_false : forall c q, job_exists c q = false -> ~ In q (jids c).
Proof.
  intros c q H Hq. unfold job_exists in H. unfold jids in Hq. apply in_map_iff in Hq as [x [<- Hx]].
  assert (Hb : existsb (fun j => Nat.eqb (j_jid j) (j_jid x)) (all_jobs c) = true)
    by (apply existsb_exists; exists x; split; [exact Hx | apply Nat.eqb_refl]).
  congruence.
Qed.

Section Proof.
Hypothesis Htr0 : trace spec cfg0 es0 cfg'.
Hypothesis Hf0 : ids_fresh cfg0.
Hypothesis Hall0 : all_jobs cfg0 = [j0].
Hypothesis HL : preorder (forks_of es0) j0 L.

Notation U := (trace_jobs cfg0 es0).
Notation F := (forks_of es0).
Notation T := (c_tasks cfg0).

(** (H1) A related job that precedes y in program order is an ancestor
    of y, or its task is a predecessor of y's task. *)
Hypothesis Hpred : forall a y ty, In a U -> In y U -> po L a y -> rel a y ->
  find_task T (j_tid y) = Some ty ->
  reach F a y \/ In (j_tid a) (t_preds ty) \/ In (j_tid a) (sp_later spec (j_tid y)).

(** (H2) A related job of a predecessor waited on at the spawn only, that
    precedes a spawned job k in program order, is created before k. *)
Hypothesis Hcreated : forall a k tk, In a U -> In k (forked es0) -> po L a k -> rel a k ->
  find_task T (j_tid k) = Some tk -> In (j_tid a) (t_preds tk) -> ~ In (j_tid a) (sp_later spec (j_tid k)) ->
  (j_jid a < j_jid k)%nat.

Lemma U_nodup : NoDup (map j_jid U).
Proof. exact (trace_jobs_nodup spec _ _ _ Htr0 Hf0). Qed.

Lemma U_eq : forall x y, In x U -> In y U -> j_jid x = j_jid y -> x = y.
Proof. intros x y Hx Hy E. exact (nodup_jid_eq U x y U_nodup Hx Hy E). Qed.

Lemma F_up : forall p c, In c (F p) -> (p < j_jid c)%nat.
Proof. intros p c H. exact (proj1 (proj1 (forks_bounds spec _ _ _ Htr0 Hf0) p c H)). Qed.

Lemma F_uniq : forall p q c c', In c (F p) -> In c' (F q) -> j_jid c = j_jid c' -> p = q /\ c = c'.
Proof.
  intros p q c c' H1' H2' E. apply forks_of_iff in H1', H2'.
  exact (fork_unique es0 p q c c' (proj1 (proj2 (forks_bounds spec _ _ _ Htr0 Hf0))) H1' H2' E).
Qed.

Lemma F_nodup : forall p, NoDup (map j_jid (F p)).
Proof.
  intros p. pose proof (proj1 (proj2 (forks_bounds spec _ _ _ Htr0 Hf0))) as Hnd. clear -Hnd.
  induction es0 as [| e es IH]; [constructor |]. destruct e; simpl in *; try exact (IH Hnd).
  apply NoDup_cons_iff in Hnd as [Hn Hnd]. destruct (Nat.eqb j p); [| exact (IH Hnd)].
  simpl. constructor; [| exact (IH Hnd)]. intros Hin. apply Hn.
  apply in_map_iff in Hin as [x [Ex Hx]]. rewrite <- Ex. apply in_map. exact (forks_of_forked _ _ _ Hx).
Qed.

Lemma L_nodup : NoDup (map j_jid L).
Proof. exact (preorder_nodup F F_up F_uniq F_nodup j0 L HL). Qed.

Lemma U_L : forall x, In x U -> In x L.
Proof.
  intros x Hx. apply (preorder_reach F _ _ HL). unfold trace_jobs in Hx. rewrite Hall0 in Hx.
  destruct Hx as [<- | Hx]; [constructor |].
  apply (trace_reach spec cfg0 es0 cfg' Htr0 F j0 (forks_of_in es0)); [| exact Hx].
  intros a Ha. unfold jids in Ha. rewrite Hall0 in Ha. destruct Ha as [<- | []].
  exists j0. split; [constructor | reflexivity].
Qed.

Lemma in_others : forall (x y : job) l1 l2 l3, In x (l1 ++ y :: l2 ++ l3) -> j_jid x <> j_jid y ->
  In x (l1 ++ l2 ++ l3).
Proof.
  intros x y l1 l2 l3 H Hn. apply in_app_or in H as [H | [<- | H]]; [apply in_or_app; left; exact H | congruence |].
  apply in_or_app. right. exact H.
Qed.

(** What y waits for survives a step that y takes no part in. *)
Lemma W_step : forall S S' c e c2 es y a,
  SIDE S c (e :: es) -> config_step spec c e c2 -> trace spec c2 es cfg' ->
  (forall q, actor e = Some q -> In q S') -> incl S S' ->
  In y (all_jobs c) -> ~ In (j_jid y) S' ->
  In a U -> acts (j_jid a) es -> j_jid a <> j_jid y -> po L a y ->
  W c y a -> W c2 y a.
Proof.
  intros S S' c e c2 es y a Hside Hs Htr Ha Hi Hy Hyu HaU Hacts Hne Hpo Hw.
  destruct Hside as [Hf [HT [[pre [Epre _]] [Hu [Hk Htd]]]]].
  assert (Hex : In (j_jid a) (jids c) -> In (j_jid a) (jids c2))
    by (intros Hj; exact (exists_persist _ _ _ _ _ Hs Htr Hf Hj Hacts)).
  assert (HyS : ~ In (j_jid y) S) by (intros H; exact (Hyu (Hi _ H))).
  assert (Hf2 : ids_fresh c2) by exact (step_fresh _ _ _ _ Hs Hf).
  assert (HT2 : c_tasks c2 = c_tasks c) by exact (proj1 (step_shape _ _ _ _ Hs)).
  pose proof (in_dec Nat.eq_dec (j_jid a) (jids c)) as Hdec.
  destruct Hs.
  - (* Local *)
    assert (Hjy : j_jid j <> j_jid y) by (intros E; apply Hyu; rewrite <- E; apply Ha; reflexivity).
    unfold W in *; simpl in *.
    destruct Hw as [[Hj [Ho | Hw]] | Hw]; [left; split; [exact (Hex Hj) |] | left; split; [exact (Hex Hj) |] | right; exact Hw].
    + left. unfold upd_over. destruct (Nat.eqb (j_jid y) (j_jid j)) eqn:E; [apply Nat.eqb_eq in E; congruence | exact Ho].
    + right. exact Hw.
  - (* Terminate *)
    unfold W in *; simpl in *.
    destruct Hw as [[Hj Ho] | Hw]; [left; split; [exact (Hex Hj) | exact Ho] | right; exact Hw].
  - (* WaitNewTask *)
    rename H into Ht, H0 into Hprem, H1 into Ejids.
    unfold W in *; simpl in *.
    destruct Hw as [[Hj [Ho | [w0 [Hw0 Hin]]]] | [w0 [Hw0 Hin]]].
    + left. split; [exact (Hex Hj) | left; exact Ho].
    + left. split; [exact (Hex Hj) |]. right.
      apply in_app_or in Hw0 as [Hw0 | [Ew | Hw0]].
      * exists w0. split; [apply in_or_app; left; exact Hw0 | exact Hin].
      * injection Ew as <- <-. eexists. split; [apply in_or_app; right; left; reflexivity |].
        simpl. apply in_or_app. right. exact Hin.
      * exists w0. split; [apply in_or_app; right; right; exact Hw0 | exact Hin].
    + apply in_app_or in Hw0 as [Hw0 | [Ew | Hw0]];
        [right; exists w0; split; [apply in_or_app; left; exact Hw0 | exact Hin] | |
         right; exists w0; split; [apply in_or_app; right; right; exact Hw0 | exact Hin]].
      injection Ew as -> ->.
      destruct (Nat.eq_dec (j_tid a) t) as [Et | Net].
      2: { right. eexists. split; [apply in_or_app; right; left; reflexivity |].
           simpl. apply in_in_remove; assumption. }
      (* y now takes a's task: a must exist already *)
      destruct Hdec as [Hj | Hn].
      * left. split; [exact (Hex Hj) |]. right. eexists. split; [apply in_or_app; right; left; reflexivity |].
        simpl. apply in_or_app. left. rewrite Ejids.
        unfold Linearization.jids, all_jobs in Hj. simpl in Hj. apply in_map_iff in Hj as [a0 [Ea0 Ha0]].
        (* a0 is a's record: same id, so same task *)
        destruct (Htd a0 ltac:(unfold all_jobs; simpl; exact Ha0)) as [z0 [Hz0 [Ez0 Tz0]]].
        assert (Ez : z0 = a) by exact (U_eq z0 a Hz0 HaU (eq_trans Ez0 Ea0)). subst z0.
        assert (Hao : In a0 (jr ++ map fst (jw1 ++ jw2))).
        { rewrite map_app in *. simpl in Ha0.
          apply in_app_or in Ha0 as [H | H]; [apply in_or_app; left; exact H |].
          apply in_app_or in H as [H | [H | H]].
          - apply in_or_app. right. apply in_or_app. left. exact H.
          - subst. congruence.
          - apply in_or_app. right. apply in_or_app. right. exact H. }
        apply filter_In. split; [| apply negb_true_iff, Nat.eqb_neq; exact Hne].
        apply in_map_iff. exists a0. split; [exact Ea0 |].
        apply filter_In. split; [exact Hao | apply Nat.eqb_eq; rewrite <- Tz0; exact Et].
      * exfalso.
        match type of Htr with trace _ ?c3 _ _ =>
          assert (Hn2 : ~ In (j_jid a) (Linearization.jids c3))
            by (unfold Linearization.jids, all_jobs in *; simpl in *; rewrite !map_app in *; exact Hn) end.
        destruct (created_later _ _ _ Htr _ Hacts Hn2) as [k [Hk' Ek]].
        assert (HkU : In k U).
        { unfold trace_jobs. apply in_or_app. right. rewrite Epre. apply forked_app.
          simpl. exact Hk'. }
        assert (Eka : k = a) by exact (U_eq k a HkU HaU Ek). subst k.
        assert (HF : forall q k, In (EFork q k) es -> In k (F q)).
        { intros q k Hq. apply forks_of_iff. rewrite Epre. apply in_or_app. right. right. exact Hq. }
        destruct (created_by spec F _ _ _ Htr Hf2 HF a Hk') as [z [Hz [Hr Hm]]].
        destruct (Nat.eq_dec (j_jid z) (j_jid y)) as [Ez | Nez].
        -- destruct (reach_jid F z y a Hr (eq_sym Ez)) as [-> | Hry].
           ++ apply Hn2. apply in_map. exact Hz.
           ++ assert (HyU : In y U) by (apply Hu; [exact Hy | exact HyS]).
              exact (po_asym L a y L_nodup Hpo (po_reach F j0 L HL y a (U_L y HyU) Hry (fun E => Hne (eq_sym E)))).
        -- apply (Hprem z); [| rewrite <- Et; exact Hm].
           unfold all_jobs in Hz. simpl in Hz. rewrite map_app in *. simpl in Hz.
           apply in_app_or in Hz as [Hz | Hz]; [apply in_or_app; left; exact Hz |].
           apply in_or_app. right. apply in_app_or in Hz as [Hz | [Hz | Hz]]; [apply in_or_app; left; exact Hz | | apply in_or_app; right; exact Hz].
           exfalso. apply Nez. rewrite <- Hz. reflexivity.
  - (* DepElim *)
    rename H into Hjid, H0 into Hcase.
    unfold W in *; simpl in *.
    assert (Hsup : forall x, In x (ov (j_jid j)) -> In x over').
    { intros x Hx. destruct Hcase as [[_ ->] | [? [? [_ [_ [_ [_ ->]]]]]]]; [exact Hx | right; exact Hx]. }
    destruct Hw as [[Hj [Ho | [w0 [Hw0 Hin]]]] | [w0 [Hw0 Hin]]].
    + left. split; [exact (Hex Hj) |]. left. unfold upd_over.
      destruct (Nat.eqb (j_jid y) (j_jid j)) eqn:E; [apply Nat.eqb_eq in E; rewrite E in Ho; exact (Hsup _ Ho) | exact Ho].
    + left. split; [exact (Hex Hj) |].
      apply in_app_or in Hw0 as [Hw0 | [Ew | Hw0]].
      * right. exists w0. split; [apply in_or_app; left; exact Hw0 | exact Hin].
      * injection Ew as <- <-. destruct (Nat.eq_dec (j_jid a) jid) as [Ea | Nea].
        -- destruct Hcase as [[Hnx _] | [j2 [φ [_ [_ [_ [_ Eo]]]]]]].
           ++ exfalso. apply (job_exists_false _ _ Hnx). rewrite <- Ea. exact Hj.
           ++ left. unfold upd_over. rewrite Nat.eqb_refl, Eo. left. exact (eq_sym Ea).
        -- right. eexists. split; [apply in_or_app; right; left; reflexivity |].
           simpl. apply in_in_remove; assumption.
      * right. exists w0. split; [apply in_or_app; right; right; exact Hw0 | exact Hin].
    + right. apply in_app_or in Hw0 as [Hw0 | [Ew | Hw0]].
      * exists w0. split; [apply in_or_app; left; exact Hw0 | exact Hin].
      * injection Ew as <- <-. eexists. split; [apply in_or_app; right; left; reflexivity | exact Hin].
      * exists w0. split; [apply in_or_app; right; right; exact Hw0 | exact Hin].
  - (* FinishWait *)
    unfold W in *; simpl in *.
    destruct Hw as [[Hj [Ho | [w0 [Hw0 Hin]]]] | [w0 [Hw0 Hin]]].
    + left. split; [exact (Hex Hj) | left; exact Ho].
    + apply in_app_or in Hw0 as [Hw0 | [Ew | Hw0]];
        [left; split; [exact (Hex Hj) | right; exists w0; split; [apply in_or_app; left; exact Hw0 | exact Hin]] |
         injection Ew as _ <-; simpl in Hin; contradiction |
         left; split; [exact (Hex Hj) | right; exists w0; split; [apply in_or_app; right; exact Hw0 | exact Hin]]].
    + apply in_app_or in Hw0 as [Hw0 | [Ew | Hw0]];
        [right; exists w0; split; [apply in_or_app; left; exact Hw0 | exact Hin] |
         injection Ew as _ <-; simpl in Hin; contradiction |
         right; exists w0; split; [apply in_or_app; right; exact Hw0 | exact Hin]].
  - (* Fork *)
    assert (Hyn : j_jid y <> n).
    { intros E. pose proof (proj2 Hf y Hy) as Hl. simpl in Hl. lia. }
    unfold W in *; simpl in *.
    destruct Hw as [[Hj [Ho | [w0 [Hw0 Hin]]]] | [w0 [Hw0 Hin]]].
    + left. split; [exact (Hex Hj) |]. left. unfold upd_over.
      destruct (Nat.eqb (j_jid y) n) eqn:E; [apply Nat.eqb_eq in E; contradiction | exact Ho].
    + left. split; [exact (Hex Hj) |]. right. exists w0. split; [right; exact Hw0 | exact Hin].
    + right. exists w0. split; [right; exact Hw0 | exact Hin].
Qed.

(** A job just forked waits for every related job that precedes it. *)
Lemma W_child : forall S S' c e c2 es y a,
  SIDE S c (e :: es) -> config_step spec c e c2 -> trace spec c2 es cfg' ->
  (forall q, actor e = Some q -> In q S') -> incl S S' ->
  (exists q, e = EFork q y) ->
  In a U -> ~ reach F a y -> acts (j_jid a) es -> j_jid a <> j_jid y -> po L a y -> rel a y ->
  W c2 y a.
Proof.
  intros S S' c e c2 es y a [Hf [HT [[pre [Epre _]] [Hu [Hk Htd]]]]] Hs Htr Ha Hi [q Ee] HaU Hnr Hacts Hne Hpo Hrel.
  assert (HyF : In y (F q)) by (apply forks_of_iff; rewrite Epre, Ee; apply in_or_app; right; left; reflexivity).
  assert (Hyk : In y (forked es0)) by (apply (fork_in_forked _ q); rewrite Epre, Ee; apply in_or_app; right; left; reflexivity).
  assert (HyU : In y U) by (unfold trace_jobs; apply in_or_app; right; exact Hyk).
  assert (Hf2 : ids_fresh c2) by exact (step_fresh _ _ _ _ Hs Hf).
  destruct (forks_bounds spec _ _ _ Htr Hf2) as [_ [_ Hb2]].
  pose proof (in_dec Nat.eq_dec (j_tid a) (sp_later spec (j_tid y))) as Hdl.
  pose proof (acts_exists spec _ _ _ Htr (j_jid a) Hacts) as Hae.
  destruct Hs; try discriminate Ee.
  injection Ee as Eq Ey. subst y. simpl in *.
  rename H into Hh, H0 into Hft, H1 into Ep, H2 into Ei.
  destruct (find_task_id _ _ _ Hft) as [Et _].
  rewrite ?Et in Hdl. simpl in HT. rewrite HT in Hft.
  assert (Hft' : find_task (c_tasks cfg0) (j_tid (mk_child n t args (merge (j_frame j) (j_lstate j) g))) = Some t)
    by (simpl; rewrite Et; exact Hft).
  destruct (Hpred a _ t HaU HyU Hpo Hrel Hft') as [Hr | [Hp | Hl]].
  - (* an ancestor is excluded *)
    exfalso. exact (Hnr Hr).
  - destruct Hdl as [Hl | Hnl].
    + right. eexists. split; [left; reflexivity | exact Hl].
    + pose proof (Hcreated a _ t HaU Hyk Hpo Hrel Hft' (eq_ind _ (fun x => In _ (t_preds x)) Hp _ eq_refl)
                    ltac:(simpl; rewrite Et; exact Hnl)) as Hlt.
      simpl in Hlt.
      pose proof (Hae ltac:(simpl; lia)) as Hj2.
      left. split; [exact Hj2 |]. right. eexists. split; [left; reflexivity |]. simpl.
      rewrite Ei, Ep.
      unfold Linearization.jids, all_jobs in Hj2. simpl in Hj2.
      assert (Ha0o : exists a0, In a0 (jr1 ++ jr2 ++ map fst jw) /\ j_jid a0 = j_jid a).
      { rewrite !map_app in Hj2. simpl in Hj2.
        apply in_app_or in Hj2 as [H | [H | H]].
        - apply in_app_or in H as [H | [H | H]].
          + apply in_map_iff in H as [a0 [Ea0 Ha0]]. exists a0. split; [apply in_or_app; left; exact Ha0 | exact Ea0].
          + exfalso. apply Hnr. apply (R_child F a a _ (R_self F a)). rewrite <- H. first [rewrite <- Eq; exact HyF | rewrite Eq; exact HyF | subst; exact HyF].
          + apply in_map_iff in H as [a0 [Ea0 Ha0]]. exists a0.
            split; [apply in_or_app; right; apply in_or_app; left; exact Ha0 | exact Ea0].
        - lia.
        - apply in_map_iff in H as [a0 [Ea0 Ha0]]. exists a0.
          split; [apply in_or_app; right; apply in_or_app; right; exact Ha0 | exact Ea0]. }
      destruct Ha0o as [a0 [Ha0o Ea0]].
      destruct (Htd a0) as [z0 [Hz0 [Ez0 Tz0]]].
      { unfold all_jobs; simpl; rewrite map_app in *.
        apply in_app_or in Ha0o as [H | H]; [apply in_or_app; left; apply in_or_app; left; exact H |].
        apply in_app_or in H as [H | H];
          [apply in_or_app; left; apply in_or_app; right; right; exact H | apply in_or_app; right; exact H]. }
      assert (Ez : z0 = a) by exact (U_eq z0 a Hz0 HaU (eq_trans Ez0 Ea0)). subst z0.
      apply in_map_iff. exists a0. split; [exact Ea0 |]. apply filter_In. split; [exact Ha0o |].
      apply existsb_exists. exists (j_tid a). split; [exact Hp | rewrite <- Tz0; apply Nat.eqb_refl].
  - right. eexists. split; [left; reflexivity |]. simpl in Hl |- *. rewrite Et in Hl. exact Hl.
Qed.

Lemma inv_step : forall S S' c e c2 es,
  SIDE S c (e :: es) -> config_step spec c e c2 -> trace spec c2 es cfg' ->
  (forall q, actor e = Some q -> In q S') -> incl S S' ->
  INV S c (e :: es) -> INV S' c2 es.
Proof.
  intros S S' c e c2 es Hside Hs Htr Ha Hi Hinv y a Hy Hyu HaU Hau Hacts Hne Hpo Hrel.
  destruct (step_origin spec _ _ _ Hs y Hy) as [Hyc | [[z [_ [Ez [_ [_ Ae]]]]] | [z [t [_ [Ee _]]]]]].
  - apply (W_step S S' c e c2 es y a Hside Hs Htr Ha Hi Hyc Hyu HaU Hacts Hne Hpo).
    apply Hinv; try assumption.
    + intros H. exact (Hyu (Hi _ H)).
    + destruct Hacts as [e' [He' Ha']]. exists e'. split; [right; exact He' | exact Ha'].
  - exfalso. apply Hyu. rewrite <- Ez. exact (Ha _ Ae).
  - exact (W_child S S' c e c2 es y a Hside Hs Htr Ha Hi (ex_intro _ _ Ee) HaU Hau Hacts Hne Hpo Hrel).
Qed.

Lemma inv_init : SIDE [] cfg0 es0 /\ INV [] cfg0 es0.
Proof.
  split.
  - split; [exact Hf0 | split; [reflexivity | split; [exists []; split; [reflexivity | intros q [e [[] _]]] |]]].
    split; [intros y Hy _; unfold trace_jobs; apply in_or_app; left; exact Hy |].
    split; [intros q k H; right; exact H |].
    intros y Hy. exists y. split; [unfold trace_jobs; apply in_or_app; left; exact Hy | split; reflexivity].
  - intros y a Hy _ _ _ _ Hne Hpo _. exfalso. rewrite Hall0 in Hy. destruct Hy as [<- | []].
    assert (EL : exists subs, L = j0 :: concat subs) by (inversion HL; eauto).
    destruct EL as [subs EL]. pose proof L_nodup as Hnd. rewrite EL in Hnd, Hpo.
    destruct Hpo as [l1 [l2 [E Hin]]]. simpl in E, Hnd.
    destruct l1 as [| x l1]; simpl in E; injection E as E1 E2; [congruence |].
    apply NoDup_cons_iff in Hnd as [Hn _]. apply Hn. rewrite E2.
    apply in_or_app. right. right. exact Hin.
Qed.

Lemma po_jid : forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' -> po L a b -> po L a' b'.
Proof. intros a a' b b' Ea Eb [l1 [l2 [E H]]]. exists l1, l2. rewrite <- Ea, <- Eb. auto. Qed.

(** An ancestor of an existing job has acted: it forked. *)
Lemma anc_acted : forall S c es y a, SIDE S c es -> trace spec c es cfg' -> In y (all_jobs c) ->
  reach F a y -> j_jid a <> j_jid y -> In (j_jid a) S.
Proof.
  intros S c es y a [Hf [_ [_ [_ [Hk _]]]]] Htr Hy Hr Hne.
  destruct (reach_child F a y Hr) as [-> | [m [Hm Hry]]]; [exfalso; exact (Hne eq_refl) |].
  apply forks_of_iff in Hm. destruct (Hk _ _ Hm) as [HS | Hes]; [exact HS | exfalso].
  destruct (forks_bounds spec _ _ _ Htr Hf) as [_ [_ Hb]].
  pose proof (Hb m (fork_in_forked _ _ _ Hes)) as Hge.
  pose proof (proj2 Hf y Hy) as Hlt.
  destruct (reach_up F F_up m y Hry) as [<- | Hlt2]; lia.
Qed.

(** Along the execution, at each job's first action, the wait sets are complete. *)
Lemma walk : forall S c es B, blk_f spec S c es cfg' B -> SIDE S c es -> INV S c es ->
  incl (map fst B) U /\
  (forall pre p cp post, B = pre ++ (p, cp) :: post -> waits_at spec (po L) p cp post) /\
  (forall pre p cp post, B = pre ++ (p, cp) :: post ->
     exists es', (exists pre', es0 = pre' ++ es' /\ ~ acts (j_jid p) pre') /\ first_act es' = Some (j_jid p) /\
       forall a, In a U -> ~ reach F a p -> acts (j_jid a) es' -> j_jid a <> j_jid p -> po L a p -> rel a p ->
       W cp p a).
Proof.
  intros S c es B H. remember cfg' as cf eqn:Ecf in H. revert Ecf.
  induction H as [S c | S c j e c2 es cf B Hs Hact Hj HjS H IH | S c e c2 es cf B Hs Hact H IH];
    intros Ecf Hside Hinv; try subst cf.
  - split; [intros x [] | split; intros pre p cp post E; destruct pre; discriminate E].
  - pose proof (blk_f_trace spec _ _ _ _ _ H) as Htr.
    assert (Ha' : forall q, actor e = Some q -> In q (j_jid j :: S)) by (intros q Hq; rewrite Hact in Hq; injection Hq as <-; left; reflexivity).
    assert (Hi' : incl S (j_jid j :: S)) by (intros x Hx; right; exact Hx).
    destruct (IH eq_refl (side_step _ _ _ _ _ _ Hside Hs Ha' Hi') (inv_step _ _ _ _ _ _ Hside Hs Htr Ha' Hi' Hinv)) as [IHu [IHw IHr]].
    pose proof Hside as Hside0.
    destruct Hside as [Hf [HT [Hpre [Hu Hk]]]].
    split.
    + intros x [<- | Hx]; [| exact (IHu x Hx)].
      apply Hu; [unfold all_jobs; apply in_or_app; left; exact Hj | exact HjS].
    + split; cycle 1.
      { intros pre p cp post E. destruct pre as [| x pre]; simpl in E.
        2: { injection E as _ E. exact (IHr pre p cp post E). }
        injection E as Ep Ec Epost. subst p cp post.
        exists (e :: es). split; [destruct Hpre as [pre' [Epre' Hpa]]; exists pre'; split; [exact Epre' | intros Hj'; exact (HjS (Hpa _ Hj'))] |].
        split; [simpl; rewrite Hact; reflexivity |].
        intros a HaU Hnr Ha2 Hne Hpo Hrel.
        exact (Hinv j a ltac:(unfold all_jobs; apply in_or_app; left; exact Hj) HjS HaU Hnr Ha2 Hne Hpo Hrel). }
      intros pre p cp post E. destruct pre as [| x pre]; simpl in E.
      2: { injection E as _ E. exact (IHw pre p cp post E). }
      injection E as Ep Ec Epost. subst p cp post.
      intros y Hy Hyid a Ha Hb Hd.
      assert (Hids : forall z, In (j_jid z) (map (fun x => j_jid (fst x)) B) -> ~ In (j_jid z) (j_jid j :: S)).
      { intros z Hz. apply in_map_iff in Hz as [[z' cz] [Ez Hz]]. simpl in Ez. rewrite <- Ez.
        exact (proj1 (blk_f_ids spec _ _ _ _ _ H z' cz Hz)). }
      assert (HyS : ~ In (j_jid y) S).
      { destruct Hyid as [Ey | Hy']; [rewrite Ey; exact HjS | intros HS; exact (Hids y Hy' (or_intror HS))]. }
      apply in_map_iff in Ha as [[a' ca] [Ea Ha]]. simpl in Ea. subst a'.
      destruct (blk_f_ids spec _ _ _ _ _ H a ca Ha) as [HaS Hacts].
      assert (HaU : In a U) by (apply IHu; apply in_map_iff; exists (a, ca); auto).
      assert (Hne : j_jid a <> j_jid y).
      { intros E. apply (po_irrefl L a L_nodup). exact (po_jid a a y a eq_refl (eq_sym E) Hb). }
      assert (Hacts' : acts (j_jid a) (e :: es)) by (destruct Hacts as [e' [He' Hae]]; exists e'; split; [right |]; assumption).
      assert (Hnr : ~ reach F a y).
      { intros Hr. apply HaS. right. exact (anc_acted S c (e :: es) y a Hside0 (TR_Step _ _ _ _ _ _ Hs Htr) Hy Hr Hne). }
      destruct (Hinv y a Hy HyS HaU Hnr Hacts' Hne Hb Hd) as [[Hjd Hw] | [w [Hw Ht]]].
      * left. unfold jids in Hjd. apply in_map_iff in Hjd as [a0 [Ea0 Ha0]]. exists a0. auto.
      * right. exists w. split; [exact Hw |]. intros E. rewrite E in Ht. exact Ht.
  - pose proof (blk_f_trace spec _ _ _ _ _ H) as Htr.
    assert (Hi' : incl S S) by (intros x Hx; exact Hx).
    exact (IH eq_refl (side_step _ _ _ _ _ _ Hside Hs Hact Hi') (inv_step _ _ _ _ _ _ Hside Hs Htr Hact Hi' Hinv)).
Qed.

(** The wait sets are complete with respect to program order. *)
Theorem waits_complete_po : forall B, blk_f spec [] cfg0 es0 cfg' B -> waits_complete spec (po L) B.
Proof.
  intros B HB pre p c post E. destruct inv_init as [Hs Hi].
  exact (proj1 (proj2 (walk [] cfg0 es0 B HB Hs Hi)) pre p c post E).
Qed.

(** At each job's first action, it waits for, or has overtaken, every
    related job that precedes it, is not its ancestor and acts later,
    whether that job has started or not. *)
Theorem waits_running : forall B, blk_f spec [] cfg0 es0 cfg' B ->
  forall pre p c post, B = pre ++ (p, c) :: post ->
  exists es', (exists pre', es0 = pre' ++ es' /\ ~ acts (j_jid p) pre') /\ first_act es' = Some (j_jid p) /\
    forall a, In a U -> ~ reach F a p -> acts (j_jid a) es' -> j_jid a <> j_jid p -> po L a p -> rel a p ->
    W c p a.
Proof.
  intros B HB. destruct inv_init as [Hs Hi]. exact (proj2 (proj2 (walk [] cfg0 es0 B HB Hs Hi))).
Qed.

End Proof.

End Inv.

(* ================================================================= *)
(** * 5. Program Order Is the Pre-order *)
(* ================================================================= *)

Lemma preorder_unique : forall F j L1 L2, preorder F j L1 -> preorder F j L2 -> L1 = L2.
Proof.
  intros F j L1 L2 H1. revert L2.
  enough (forall L2, preorder F j L2 -> L1 = L2) by exact H.
  revert j L1 H1.
  apply (preorder_ind' F (fun j L1 => forall L2, preorder F j L2 -> L1 = L2)).
  intros j subs Hs L2 H2. inversion H2 as [? subs2 Hs2 E2]; subst.
  f_equal. f_equal.
  clear H2. revert subs2 Hs2. induction Hs as [| c L cs subs HL Hs IH]; intros subs2 Hs2;
    inversion Hs2 as [| ? L' ? subs' HL' Hs2']; subst; [reflexivity |].
  rewrite (HL L' HL'). f_equal. exact (IH subs' Hs2').
Qed.

Lemma po_sorted : forall L, NoDup (map j_jid L) -> StronglySorted (po L) L.
Proof.
  intros L Hnd.
  assert (G : forall pre L0, L = pre ++ L0 -> StronglySorted (po L) L0).
  { intros pre L0. revert pre. induction L0 as [| x L0 IH]; intros pre E; [constructor |].
    constructor; [apply (IH (pre ++ [x])); rewrite E, <- app_assoc; reflexivity |].
    apply Forall_forall. intros y Hy. exists (map j_jid pre), (map j_jid L0).
    rewrite E, map_app. split; [reflexivity | apply in_map; exact Hy]. }
  exact (G [] L eq_refl).
Qed.

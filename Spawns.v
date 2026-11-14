(** Spawns.v -- Removing (A2) (option (a); in progress)

    [dfs_program_order] (Sequential.v) assumes (A2): the execution's jobs,
    in program order, are the jobs of the sequential run, with the same
    by-value arguments.  This file states what replaces it.  Proved:
    [pre_run_unique], [dfs_pre_run].  Still [Admitted]: [trace_pre_run].

    Idea.  Compare whole runs, not job lists.  [pre_run j g g' L] runs [j]
    as one block, recording the children it spawns with the values of
    their arguments at each fork, then each child's subtree in turn
    (pre-order).  It is deterministic ([pre_run_unique]).  Then:
    - (A1') the sequential run [dfs] is such a run ([dfs_pre_run]), when
      the rest of a parent commutes with its children's subtrees,
      including the values it passes to later newJobs.  The syntactic
      condition [spawn_ok_all] of Footprint.v already counts those values
      ([after_rd] includes the arguments of later newJobs).
    - (B'+C') a complete execution is such a run, ending in the
      execution's final state ([trace_pre_run]).  This needs:
      (S+) the forks of a job are contiguous with its local steps
           ([contiguous_f]), so a fork reads the state the job's block
           sees;
      (D+) independent jobs commute on the state and on the arguments
           they pass ([comm_sp]);
      (P)  program order is the pre-order of the fork tree ([preorder]);
      and the hypotheses of [program_order_ncb].
    Then the execution ends where the sequential run does
    ([exec_dfs_sp]), and (A2) is not needed.

    Not yet decided / known work:
    - [blk] (ProgramOrder.v) records each job's first local step; it must
      record the first action (local step or fork), so that a job whose
      body is only newJobs is in U.
    - Canonical.v's [sort_correct] is stated for [runs_seq]; it must carry
      the recorded children.  Swaps under a valid condition need nothing
      new: both jobs run NCBs, which contain no newJob ([ncb_job]).
    - (D+) for the tool: a variable passed by value is written only by the
      spawner and its ancestors (JobGen [owrites]); an ancestor precedes
      its descendants both in the trace (S+) and in program order (P), so
      the two are never swapped.  The remaining case, the spawner and an
      unrelated job, is a data dependence the analysis reports. *)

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
Require Import ProgramOrder.
Require Import Sequential.
Require Import Inline.
Require Import Footprint.
From Stdlib Require Import Logic.FunctionalExtensionality.

Open Scope list_scope.

(* ================================================================= *)
(** * 1. (S+) Forks Are Part of a Job's Block *)
(* ================================================================= *)

(** The job an event is an action of: a local step or a fork. *)
Definition actor (e : event) : option job_id :=
  match e with
  | ELocal a | EFork a _ => Some a
  | _ => None
  end.

(** No other job acts between two actions of a job. *)
Definition contiguous_f (es : list event) : Prop :=
  forall pre mid post a e1 e2,
    es = pre ++ e1 :: mid ++ e2 :: post -> actor e1 = Some a -> actor e2 = Some a ->
    forall e b, In e mid -> actor e = Some b -> b = a.

(** It strengthens (S). *)
Lemma contiguous_f_contiguous : forall es, contiguous_f es -> contiguous es.
Proof.
  intros es H pre mid post a b E Hin.
  exact (H pre mid post a (ELocal a) (ELocal a) E eq_refl eq_refl (ELocal b) b Hin eq_refl).
Qed.

(* ================================================================= *)
(** * 2. Runs That Record What They Spawn *)
(* ================================================================= *)

Section Runs.
Variable T : task_list.

(** [run_body c s s' K]: [c] runs from [s] to the end in [s'], and its
    newJobs spawn [K], each with the values of its arguments at the fork
    (as SC_ForkTask and DFS_Fork build them). *)
Inductive run_body : cmd -> state -> state -> list job -> Prop :=
  | RB_Done : forall c s s',
      ⟨ c , s ⟩ ↝* ⟨ SKIP , s' ⟩ -> run_body c s s' []
  | RB_Fork : forall c s b' s1 tid args rest t s2 K,
      ⟨ c , s ⟩ ↝* ⟨ b' , s1 ⟩ ->
      head_newjob b' = Some (tid, args, rest) ->
      find_task T tid = Some t ->
      run_body rest s1 s2 K ->
      run_body c s s2 (mk_child 0%nat t args s1 :: K).

(** The jobs of a list, each as one block, recording the children of each
    (parent id, child). *)
Inductive runs_sp : list job -> state -> state -> list (job_id * job) -> Prop :=
  | RSP_Nil : forall g, runs_sp [] g g []
  | RSP_Cons : forall j js g0 s' K g2 K',
      run_body (j_body j) (merge (j_frame j) (j_lstate j) g0) s' K ->
      runs_sp js (merge (j_frame j) g0 s') g2 K' ->
      runs_sp (j :: js) g0 g2 (map (fun c => (j_jid j, c)) K ++ K').

(** What is compared of a recorded child. *)
Definition cview (p : job_id * job) := (fst p, jview (snd p)).

(** (D+) Two jobs commute on the state and on what they spawn. *)
Definition comm_sp (a b : job) : Prop :=
  forall s s1 s2 K1 K2, runs_sp [a; b] s s1 K1 -> runs_sp [b; a] s s2 K2 ->
    s1 = s2 /\ Permutation (map cview K1) (map cview K2).

(** The pre-order run: [j] as one block, then the subtree of each child it
    spawned, in the order spawned. *)
Inductive pre_run : job -> state -> state -> list job -> Prop :=
  | PR : forall j g s' cs g' subs,
      run_body (j_body j) (merge (j_frame j) (j_lstate j) g) s' cs ->
      pre_runs cs (merge (j_frame j) g s') g' subs ->
      pre_run j g g' (j :: subs)
with pre_runs : list job -> state -> state -> list job -> Prop :=
  | PRs_Nil : forall g, pre_runs [] g g []
  | PRs_Cons : forall c cs g g1 g2 l1 l2,
      pre_run c g g1 l1 -> pre_runs cs g1 g2 l2 -> pre_runs (c :: cs) g g2 (l1 ++ l2).

(** A command at a newJob takes no step: the scheduler forks it. *)
Lemma head_newjob_stuck : forall c t args rest s c' s',
  head_newjob c = Some (t, args, rest) -> ~ ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩.
Proof.
  intros c. induction c; simpl; intros t args rest st c' st' H Hs; try discriminate.
  - destruct (head_newjob c1) as [[[t1 a1] r1] |] eqn:E; [| discriminate].
    inversion Hs; subst.
    + eapply IHc1; [reflexivity | eassumption].
    + discriminate.
  - inversion Hs.
Qed.

(** Two runs from the same configuration to configurations without a
    step end in the same one. *)
Lemma multi_stuck_det : forall c s c1 s1 c2 s2,
  ⟨ c , s ⟩ ↝* ⟨ c1 , s1 ⟩ -> ⟨ c , s ⟩ ↝* ⟨ c2 , s2 ⟩ ->
  (forall c' s', ~ ⟨ c1 , s1 ⟩ ↝ ⟨ c' , s' ⟩) ->
  (forall c' s', ~ ⟨ c2 , s2 ⟩ ↝ ⟨ c' , s' ⟩) ->
  c1 = c2 /\ s1 = s2.
Proof.
  intros c s c1 s1 c2 s2 H1. revert c2 s2.
  induction H1 as [c s | ca sa cb sb cc sc Hstep Hmulti IH]; intros c2 s2 H2 N1 N2.
  - inversion H2 as [| ? ? c' s' ? ? Hs]; subst; [split; reflexivity |].
    exfalso. exact (N1 _ _ Hs).
  - inversion H2 as [| ? ? c' s' ? ? Hs Hm]; subst.
    + exfalso. exact (N2 _ _ Hstep).
    + destruct (step_det _ _ _ _ _ _ Hstep Hs) as [<- <-]. exact (IH _ _ Hm N1 N2).
Qed.

Lemma skip_stuck : forall s c' s', ~ ⟨ SKIP , s ⟩ ↝ ⟨ c' , s' ⟩.
Proof. intros s c' s' H. inversion H. Qed.

(** A block ends in one state and spawns one list of children. *)
Lemma run_body_det : forall c s s1 s2 K1 K2,
  run_body c s s1 K1 -> run_body c s s2 K2 -> s1 = s2 /\ K1 = K2.
Proof.
  intros c s s1 s2 K1 K2 H1. revert s2 K2.
  induction H1 as [c s s1 R1 | c s b1 sb1 tid1 args1 rest1 t1 s1 K1 R1 Hh1 Ht1 H1 IH];
    intros s2 K2 H2;
    inversion H2 as [? ? ? R2 | ? ? b2 sb2 tid2 args2 rest2 t2 ? K2' R2 Hh2 Ht2 H2']; subst.
  - split; [exact (multi_skip_det _ _ _ _ R1 R2) | reflexivity].
  - exfalso. destruct (multi_stuck_det _ _ _ _ _ _ R1 R2 (skip_stuck _)
                        (fun c' s' => head_newjob_stuck _ _ _ _ _ c' s' Hh2)) as [<- _].
    discriminate.
  - exfalso. destruct (multi_stuck_det _ _ _ _ _ _ R1 R2
                        (fun c' s' => head_newjob_stuck _ _ _ _ _ c' s' Hh1) (skip_stuck _))
      as [-> _].
    discriminate.
  - destruct (multi_stuck_det _ _ _ _ _ _ R1 R2
                (fun c' s' => head_newjob_stuck _ _ _ _ _ c' s' Hh1)
                (fun c' s' => head_newjob_stuck _ _ _ _ _ c' s' Hh2)) as [<- <-].
    rewrite Hh1 in Hh2. injection Hh2 as <- <- <-.
    rewrite Ht1 in Ht2. injection Ht2 as <-.
    destruct (IH _ _ H2') as [<- <-]. split; reflexivity.
Qed.

Scheme pre_run_mut := Induction for pre_run Sort Prop
  with pre_runs_mut := Induction for pre_runs Sort Prop.

(** Pre-order runs are deterministic. *)
Lemma pre_run_unique : forall j g g1 g2 l1 l2,
  pre_run j g g1 l1 -> pre_run j g g2 l2 -> g1 = g2 /\ l1 = l2.
Proof.
  intros j g g1 g2 l1 l2 H1. revert g2 l2.
  apply (pre_run_mut
           (fun j g g1 l1 _ => forall g2 l2, pre_run j g g2 l2 -> g1 = g2 /\ l1 = l2)
           (fun cs g g1 l1 _ => forall g2 l2, pre_runs cs g g2 l2 -> g1 = g2 /\ l1 = l2));
    [| | | exact H1].
  - intros j0 g0 s' cs g' subs Hb _ IH g2 l2 H2.
    inversion H2 as [? ? s'' cs' ? subs' Hb' Hs']; subst.
    destruct (run_body_det _ _ _ _ _ _ Hb Hb') as [<- <-].
    destruct (IH _ _ Hs') as [<- <-]. split; reflexivity.
  - intros g0 g2 l2 H2. inversion H2; subst. split; reflexivity.
  - intros c cs g0 ga gb la lb _ IHc _ IHcs g2 l2 H2.
    inversion H2 as [| ? ? ? ga' ? la' lb' Hc' Hcs']; subst.
    destruct (IHc _ _ Hc') as [<- <-]. destruct (IHcs _ _ Hcs') as [<- <-].
    split; reflexivity.
Qed.

(** ** Pre-order runs depend only on their footprint *)

Lemma head_writes : forall c w a rest,
  head_newjob c = Some (w, a, rest) -> incl (writes rest) (writes c).
Proof.
  intros c. induction c; simpl; intros wq aq rest H; try discriminate.
  - destruct (head_newjob c1) as [[[w' a'] c1'] |] eqn:E; [| discriminate].
    injection H as -> -> <-. simpl. intros y Hy. apply in_app_or in Hy as [Hy | Hy];
      apply in_or_app; [left | right; exact Hy].
    eapply IHc1; [first [reflexivity | exact E] | exact Hy].
  - injection H as -> -> <-. intros y [].
Qed.

(** A block changes only what its code writes. *)
Lemma run_body_unch : forall c s s' K l,
  run_body c s s' K -> ~ In (base l) (writes c) -> s' l = s l.
Proof.
  intros c s s' K l H. induction H as [c s s' R | c s b' s1 tid args rest t s2 K R Hh Ht H IH];
    intros Hn.
  - exact (multi_step_unwritten _ _ _ _ _ R Hn).
  - destruct (multi_shape _ _ _ _ R) as [_ [Wb _]].
    rewrite IH by (intro Hw; apply Hn; apply Wb; apply (head_writes _ _ _ _ Hh); exact Hw).
    exact (multi_step_unwritten _ _ _ _ _ R Hn).
Qed.

(** A block depends only on the names its code mentions, and spawns the
    same children from states that agree on them. *)
Lemma run_body_on : forall c s s' K, run_body c s s' K ->
  forall S t, incl (cbases c) S -> eqon S s t ->
  exists t', run_body c t t' K /\ eqon S s' t'.
Proof.
  intros c s s' K H. induction H as [c s s' R | c s b' s1 tid args rest t s2 K R Hh Ht H IH];
    intros S u Hi He.
  - destruct (multi_on _ _ _ _ R S u Hi He) as [u' [Ru Eu]].
    exists u'. split; [constructor; exact Ru | exact Eu].
  - destruct (multi_on _ _ _ _ R S u Hi He) as [u1 [Ru E1]].
    destruct (multi_shape _ _ _ _ R) as [Bb _].
    destruct (head_shape _ _ _ _ Hh) as [Br [Ba _]].
    destruct (IH S u1) as [u2 [R2 E2]];
      [intros y Hy; apply Hi, Bb, Br; exact Hy | exact E1 |].
    exists u2. split; [| exact E2].
    replace (mk_child 0%nat t args s1) with (mk_child 0%nat t args u1).
    + econstructor; eassumption.
    + unfold mk_child. f_equal. extensionality l. unfold restrict.
      destruct (memb (base l) args) eqn:Em; [| reflexivity].
      symmetry. apply E1. apply Hi, Bb, Ba. apply memb_In. exact Em.
Qed.

Lemma outside_frame : forall j x, In x (writes (j_body j)) -> ~ In x (shwr j) ->
  memb x (j_frame j) = true.
Proof.
  intros j x Hw Hn. destruct (memb x (j_frame j)) eqn:E; [reflexivity |].
  exfalso. apply Hn. unfold shwr. apply outside_In. split; [exact Hw | apply memb_false; exact E].
Qed.

(** A pre-order run changes only what its jobs write. *)
Combined Scheme pre_mut from pre_run_mut, pre_runs_mut.

Lemma pre_unch_all :
  (forall j g g' L, pre_run j g g' L -> forall x, ~ In (base x) (wrl L) -> g' x = g x) /\
  (forall cs g g' L, pre_runs cs g g' L -> forall x, ~ In (base x) (wrl L) -> g' x = g x).
Proof.
  apply pre_mut.
  - intros j0 g0 s' cs g1 subs Hb _ IH x Hx. simpl in Hx.
    rewrite IH by (intro Hw; apply Hx; apply in_or_app; right; exact Hw).
    unfold merge. destruct (memb (base x) (j_frame j0)) eqn:Em; [reflexivity |].
    rewrite (run_body_unch _ _ _ _ _ Hb).
    + unfold merge. rewrite Em. reflexivity.
    + intro Hw. assert (Hs : ~ In (base x) (shwr j0))
        by (intro Hs; apply Hx; apply in_or_app; left; exact Hs).
      rewrite (outside_frame _ _ Hw Hs) in Em. discriminate.
  - intros g0 x _. reflexivity.
  - intros c cs g0 g1 g2 l1 l2 _ IHc _ IHcs x Hx. unfold wrl in Hx. rewrite flat_map_app in Hx.
    rewrite IHcs, IHc; [reflexivity | |]; intro Hw; apply Hx; apply in_or_app; auto.
Qed.

Definition pre_unch := proj1 pre_unch_all.
Definition pre_unch_s := proj2 pre_unch_all.

Lemma pre_on : forall j g g' L, pre_run j g g' L ->
  forall h, eqon (fpl L) g h ->
  exists h', pre_run j h h' L /\ eqon (fpl L) g' h' /\
             (forall x, ~ In (base x) (wrl L) -> h' x = h x).
Proof.
  intros j g g' L H.
  apply (pre_run_mut
    (fun j g g' L _ => forall h, eqon (fpl L) g h ->
       exists h', pre_run j h h' L /\ eqon (fpl L) g' h' /\
                  (forall x, ~ In (base x) (wrl L) -> h' x = h x))
    (fun cs g g' L _ => forall h, eqon (fpl L) g h ->
       exists h', pre_runs cs h h' L /\ eqon (fpl L) g' h' /\
                  (forall x, ~ In (base x) (wrl L) -> h' x = h x)));
    [| | | exact H].
  - intros j0 g0 s' cs g1 subs Hb Hs IH h He.
    set (F := j_frame j0) in *.
    assert (Hi : eqon (cbases (j_body j0)) (merge F (j_lstate j0) g0) (merge F (j_lstate j0) h)).
    { intros l Hl. unfold merge. destruct (memb (base l) F) eqn:Em; [reflexivity |].
      apply He. simpl. apply in_or_app. left. unfold shfp. apply outside_In.
      split; [exact Hl | apply memb_false; exact Em]. }
    destruct (run_body_on _ _ _ _ Hb _ _ (incl_refl _) Hi) as [t' [Rt Et]].
    destruct (IH (merge F h t')) as [h' [Rh [E' U']]].
    { intros x Hx. unfold merge. destruct (memb (base x) F) eqn:Em.
      - apply He. simpl. apply in_or_app. right. exact Hx.
      - destruct (in_dec string_dec (base x) (cbases (j_body j0))) as [Hc | Hc]; [apply Et; exact Hc |].
        assert (Hw : ~ In (base x) (writes (j_body j0))) by (intro W; apply Hc, writes_cbases, W).
        rewrite (run_body_unch _ _ _ _ x Hb Hw), (run_body_unch _ _ _ _ x Rt Hw).
        unfold merge. rewrite Em. apply He. simpl. apply in_or_app. right. exact Hx. }
    exists h'. split; [| split].
    + econstructor; eassumption.
    + intros x Hx. simpl in Hx.
      destruct (in_dec string_dec (base x) (fpl subs)) as [Hin | Hout]; [apply E'; exact Hin |].
      apply in_app_or in Hx as [Hx | Hx]; [| contradiction].
      assert (Hw : ~ In (base x) (wrl subs)) by (intro W; apply Hout, wrl_fpl, W).
      rewrite (pre_unch_s _ _ _ _ Hs x Hw), (U' x Hw).
      unfold shfp in Hx. apply outside_In in Hx as [Hx Hn].
      unfold merge. apply memb_false in Hn. fold F in Hn. rewrite Hn. apply Et. exact Hx.
    + intros x Hx. simpl in Hx.
      rewrite U' by (intro W; apply Hx; apply in_or_app; right; exact W).
      unfold merge. destruct (memb (base x) F) eqn:Em; [reflexivity |].
      rewrite (run_body_unch _ _ _ _ _ Rt).
      * unfold merge. rewrite Em. reflexivity.
      * intro Hw. assert (Hs' : ~ In (base x) (shwr j0))
          by (intro W; apply Hx; apply in_or_app; left; exact W).
        unfold F in Em. rewrite (outside_frame _ _ Hw Hs') in Em. discriminate.
  - intros g0 h He. exists h. split; [constructor | split; [exact He | reflexivity]].
  - intros c cs g0 g1 g2 l1 l2 Hc IHc Hcs IHcs h He.
    unfold fpl in He. rewrite flat_map_app in He. fold (fpl l1) (fpl l2) in He.
    destruct (IHc h) as [h1 [R1 [E1 U1]]].
    { intros x Hx. apply He. apply in_or_app. left. exact Hx. }
    destruct (IHcs h1) as [h2 [R2 [E2 U2]]].
    { intros x Hx. destruct (in_dec string_dec (base x) (fpl l1)) as [Hin | Hout];
        [apply E1; exact Hin |].
      assert (Hw : ~ In (base x) (wrl l1)) by (intro W; apply Hout, wrl_fpl, W).
      rewrite (pre_unch _ _ _ _ Hc x Hw), (U1 x Hw). apply He. apply in_or_app. right. exact Hx. }
    exists h2. split; [econstructor; eassumption | split].
    + intros x Hx. unfold fpl in Hx. rewrite flat_map_app in Hx. fold (fpl l1) (fpl l2) in Hx.
      destruct (in_dec string_dec (base x) (fpl l2)) as [Hin | Hout]; [apply E2; exact Hin |].
      apply in_app_or in Hx as [Hx | Hx]; [| contradiction].
      assert (Hw : ~ In (base x) (wrl l2)) by (intro W; apply Hout, wrl_fpl, W).
      rewrite (pre_unch_s _ _ _ _ Hcs x Hw), (U2 x Hw). apply E1. exact Hx.
    + intros x Hx. unfold wrl in Hx. rewrite flat_map_app in Hx.
      rewrite U2, U1; [reflexivity | |]; intro W; apply Hx; apply in_or_app; auto.
Qed.

(** ** The rest of a parent moves before its child's subtree *)

Lemma swap_pre : forall j g b' s1 tid args rest t g2 Lc s'' cs2 g3 kids2,
  let F := j_frame j in
  ⟨ j_body j , merge F (j_lstate j) g ⟩ ↝* ⟨ b' , s1 ⟩ ->
  head_newjob b' = Some (tid, args, rest) ->
  find_task T tid = Some t ->
  pre_run (mk_child 0%nat t args s1) (merge F g s1) g2 Lc ->
  run_body rest (merge F s1 g2) s'' cs2 ->
  pre_runs cs2 (merge F g2 s'') g3 kids2 ->
  (forall x, In x (wrl Lc) -> ~ In x (outside F (cbases rest))) ->
  (forall x, In x (outside F (writes rest)) -> ~ In x (fpl Lc)) ->
  pre_run j g g3 (j :: Lc ++ kids2).
Proof.
  intros j g b' s1 tid args rest t g2 Lc s'' cs2 g3 kids2 F R Hh Ht Hc Hr Hk D1 D2.
  set (c := mk_child 0%nat t args s1) in *.
  (* the rest of j, from the state at the newJob *)
  assert (Ea : eqon (cbases rest) (merge F s1 g2) (merge F s1 (merge F g s1))).
  { intros l Hl. destruct (memb (base l) F) eqn:Em; [unfold merge; rewrite Em; reflexivity |].
    assert (U : g2 l = merge F g s1 l).
    { apply (pre_unch _ _ _ _ Hc). intro W. apply (D1 _ W). apply outside_In.
      split; [exact Hl | apply memb_false; exact Em]. }
    unfold merge in *. rewrite Em in *. exact U. }
  destruct (run_body_on _ _ _ _ Hr _ _ (incl_refl _) Ea) as [S' [Rr Er]].
  rewrite merge_self in Rr.
  assert (Rb : run_body (j_body j) (merge F (j_lstate j) g) S' (c :: cs2))
    by (econstructor; eassumption).
  (* the child's subtree, after it *)
  assert (Ec : eqon (fpl Lc) (merge F g s1) (merge F g S')).
  { intros l Hl. unfold merge. destruct (memb (base l) F) eqn:Em; [reflexivity |].
    symmetry. apply (run_body_unch _ _ _ _ _ Rr). intro W. apply (D2 (base l)); [| exact Hl].
    apply outside_In. split; [exact W | apply memb_false; exact Em]. }
  destruct (pre_on _ _ _ _ Hc _ Ec) as [gA [Rc [EA UA]]].
  (* it ends where the dfs order does *)
  assert (Eg : gA = merge F g2 s'').
  { extensionality x.
    destruct (in_dec string_dec (base x) (fpl Lc)) as [Hin | Hout].
    - rewrite <- (EA x Hin). unfold merge at 1. destruct (memb (base x) F) eqn:Em; [reflexivity |].
      rewrite (run_body_unch _ _ _ _ _ Hr).
      + unfold merge. rewrite Em. reflexivity.
      + intro W. apply (D2 (base x)); [| exact Hin]. apply outside_In.
        split; [exact W | apply memb_false; exact Em].
    - assert (Hw : ~ In (base x) (wrl Lc)) by (intro W; apply Hout, wrl_fpl, W).
      rewrite (UA x Hw). pose proof (pre_unch _ _ _ _ Hc x Hw) as U2.
      unfold merge in *. destruct (memb (base x) F) eqn:Em; [rewrite U2; reflexivity |].
      destruct (in_dec string_dec (base x) (cbases rest)) as [Hcb | Hcb]; [symmetry; apply Er; exact Hcb |].
      assert (Hwr : ~ In (base x) (writes rest)) by (intro W; apply Hcb, writes_cbases, W).
      rewrite (run_body_unch _ _ _ _ x Rr Hwr), (run_body_unch _ _ _ _ x Hr Hwr).
      rewrite Em, U2. reflexivity. }
  subst gA. econstructor; [exact Rb |]. econstructor; eassumption.
Qed.

(** (A1') The sequential run is a pre-order run, under the syntactic
    condition of Footprint.v.  Generalizes [dfs_blocks] and
    [dfs_free_dfs]: the rest of the parent, moved before the child's
    subtree, reads nothing that subtree writes, including the arguments of
    its later newJobs. *)
Theorem dfs_pre_run : forall j g g' kids,
  dfs_free T j g g' kids -> forall w, of_task T w j -> spawn_ok_all T w ->
  pre_run j g g' (j :: kids).
Proof.
  intros j g g' kids H.
  induction H as [j g s' R
                 | j g b' s1 tid args rest t g2 g3 kids1 kids2 R Hh Ht D1 IH1 D2 IH2];
    intros w Hw Hc.
  - econstructor; [constructor; exact R | constructor].
  - pose proof (dfs_free_dfs T _ _ _ _ D1) as Sub.
    destruct Hw as [tw [Htw [Ar [Aw Nj]]]].
    destruct (multi_shape _ _ _ _ R) as [_ [_ [_ [_ Hnj]]]].
    destruct (head_shape _ _ _ _ Hh) as [_ [_ [_ [_ Hp]]]].
    destruct (Hp (reach T w) (Hnj (reach T w) Nj)) as [Rch Njr].
    destruct (multi_after _ _ _ _ R) as [Mr Mw].
    destruct (head_after _ _ _ _ Hh) as [Hr Hwr].
    assert (Cc : spawn_ok_all T tid).
    { destruct Hc as [_ Hr']. split; [exact (Hr' _ _ Rch) |].
      intros u a Hra. apply (Hr' u a). eapply R_tr; eassumption. }
    pose proof (of_task_root T tid t (mk_child 0%nat t args s1) Ht eq_refl) as Ot.
    destruct (Sub tid Ot Cc) as [_ F1].
    pose proof (IH1 tid Ot Cc) as P1.
    assert (Kt : of_task T w (cont j s1 rest)).
    { exists tw. unfold cont. simpl. split; [exact Htw | split; [| split]].
      - intros y Hy. apply Ar. apply Mr. apply Hr. apply after_rd_incl. exact Hy.
      - intros y Hy. apply Aw. apply Mw. apply Hwr. apply after_wr_incl. exact Hy.
      - exact Njr. }
    pose proof (IH2 w Kt Hc) as P2.
    inversion P2 as [? ? s'' cs2 ? ? Hb2 Hs2]; subst. unfold cont in Hb2, Hs2. simpl in Hb2, Hs2.
    assert (Fsub : Forall (spawned T w) (mk_child 0%nat t args s1 :: kids1)).
    { constructor; [exists tid, args, t, s1; auto |].
      eapply Forall_impl; [| exact F1].
      intros k [u [a [tu [s [Hr1 [Hf ->]]]]]]. exists u, a, tu, s.
      split; [eapply R_tr; eassumption | auto]. }
    rewrite Forall_forall in Fsub.
    change (pre_run j g g3 (j :: (mk_child 0%nat t args s1 :: kids1) ++ kids2)).
    eapply swap_pre; try eassumption.
    + intros x Hx Hj. unfold wrl in Hx. apply in_flat_map in Hx as [k [Hk Hx]].
      destruct (Fsub k Hk) as [u [a [tu [s [Hr1 [Hf ->]]]]]].
      destruct (proj1 Hc tw Htw u a tu Hr1 Hf) as [N1 _].
      apply (N1 x Hx). apply outside_In in Hj as [Hj _].
      apply Ar. apply Mr. apply Hr. exact Hj.
    + intros x Hx Hs. unfold fpl in Hs. apply in_flat_map in Hs as [k [Hk Hs]].
      destruct (Fsub k Hk) as [u [a [tu [s [Hr1 [Hf ->]]]]]].
      destruct (proj1 Hc tw Htw u a tu Hr1 Hf) as [_ N2].
      apply (N2 x Hs). apply outside_In in Hx as [Hx _].
      apply Aw. apply Mw. apply Hwr. exact Hx.
Qed.

End Runs.

(* ================================================================= *)
(** * 3. (P) Program Order Is the Pre-order of the Fork Tree *)
(* ================================================================= *)

(** The children [p] spawns in the trace, in order. *)
Fixpoint forks_of (es : list event) (p : job_id) : list job :=
  match es with
  | [] => []
  | EFork q c :: es' => if Nat.eqb q p then c :: forks_of es' p else forks_of es' p
  | _ :: es' => forks_of es' p
  end.

(** [preorder F j L]: [L] lists the tree below [j], whose children are
    given by [F], in pre-order. *)
Inductive preorder (F : job_id -> list job) : job -> list job -> Prop :=
  | PO : forall j subs, Forall2 (preorder F) (F (j_jid j)) subs ->
         preorder F j (j :: concat subs).

(* ================================================================= *)
(** * 4. Serializable Traces Linearize, Recording Forks (Part B') *)
(* ================================================================= *)

(** The first job to act (step or fork) in a trace. *)
Fixpoint first_act (es : list event) : option job_id :=
  match es with
  | [] => None
  | e :: es' => match actor e with Some a => Some a | None => first_act es' end
  end.

(** The forks of a trace, (parent id, new job). *)
Fixpoint fork_pairs (es : list event) : list (job_id * job) :=
  match es with
  | [] => []
  | EFork a c :: es' => (a, c) :: fork_pairs es'
  | _ :: es' => fork_pairs es'
  end.

Definition acts (a : job_id) (es : list event) : Prop :=
  exists e, In e es /\ actor e = Some a.

Definition has_act (a : job_id) (es : list event) : bool :=
  existsb (fun e => match actor e with Some b => Nat.eqb a b | None => false end) es.

Lemma has_act_iff : forall a es, has_act a es = true <-> acts a es.
Proof.
  intros a es. unfold has_act, acts. rewrite existsb_exists. split.
  - intros [e [He Hb]]. exists e. split; [exact He |].
    destruct (actor e) as [b |]; [apply Nat.eqb_eq in Hb; subst; reflexivity | discriminate].
  - intros [e [He Ha]]. exists e. split; [exact He | rewrite Ha; apply Nat.eqb_refl].
Qed.

Lemma first_act_acts : forall es a, first_act es = Some a -> acts a es.
Proof.
  induction es as [| e es IH]; simpl; intros a H; [discriminate |].
  destruct (actor e) as [b |] eqn:Eb.
  - injection H as ->. exists e. split; [left; reflexivity | exact Eb].
  - destruct (IH a H) as [e' [Hin Ha]]. exists e'. split; [right; exact Hin | exact Ha].
Qed.

Lemma contiguous_f_tail : forall e es, contiguous_f (e :: es) -> contiguous_f es.
Proof.
  intros e es H pre mid post a e1 e2 E A1 A2.
  apply (H (e :: pre) mid post a e1 e2); [rewrite E; reflexivity | exact A1 | exact A2].
Qed.

Lemma first_act_mid : forall mid a e post,
  (forall e' b, In e' mid -> actor e' = Some b -> b = a) -> actor e = Some a ->
  first_act (mid ++ e :: post) = Some a.
Proof.
  induction mid as [| e0 mid IH]; intros a e post H Ha; simpl; [rewrite Ha; reflexivity |].
  destruct (actor e0) as [b |] eqn:Eb.
  - f_equal. exact (H e0 b (or_introl eq_refl) Eb).
  - apply IH; [intros e' b' Hin; apply H; right; exact Hin | exact Ha].
Qed.

(** If a job acts again later, its next action is the next action. *)
Lemma contiguous_f_next : forall e es a,
  contiguous_f (e :: es) -> actor e = Some a -> acts a es -> first_act es = Some a.
Proof.
  intros e es a H Ha [e2 [Hin A2]]. apply in_split in Hin as [mid [post ->]].
  apply (first_act_mid _ _ _ _); [| exact A2].
  intros e' b Hin' Hb. exact (H [] mid post a e e2 eq_refl Ha A2 e' b Hin' Hb).
Qed.

Lemma skip_multi : forall s c s', ⟨ SKIP , s ⟩ ↝* ⟨ c , s' ⟩ -> c = SKIP /\ s' = s.
Proof.
  intros s c s' H. inversion H as [| ? ? ? ? ? ? Hs]; subst; [split; reflexivity | inversion Hs].
Qed.

Section Lin.
Variable T : task_list.

Lemma run_body_skip : forall s s' K, run_body T SKIP s s' K -> s' = s /\ K = [].
Proof.
  intros s s' K H. inversion H as [? ? ? R | ? ? b' s1 ? ? ? ? ? ? R Hh]; subst.
  - apply skip_multi_refl in R. split; [exact R | reflexivity].
  - apply skip_multi in R as [-> ->]. discriminate.
Qed.

Lemma run_body_step : forall c s c' s' s'' K,
  ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ -> run_body T c' s' s'' K -> run_body T c s s'' K.
Proof.
  intros c s c' s' s'' K Hs H. inversion H; subst.
  - constructor. econstructor; eassumption.
  - econstructor; [econstructor; eassumption | eassumption | eassumption | eassumption].
Qed.

(** A job with nothing left to do can be inserted anywhere, and removed. *)
Lemma runs_sp_insert : forall k pre post g g' K, j_body k = SKIP ->
  runs_sp T (pre ++ post) g g' K -> runs_sp T (pre ++ k :: post) g g' K.
Proof.
  intros k pre. induction pre as [| j pre IH]; intros post g g' K Hs H; simpl in *.
  - change K with (map (fun c => (j_jid k, c)) [] ++ K).
    econstructor; [rewrite Hs; constructor; apply MS_Refl |]. rewrite merge_back. exact H.
  - inversion H; subst. econstructor; [eassumption |]. apply IH; assumption.
Qed.

Lemma runs_sp_remove : forall k pre post g g' K, j_body k = SKIP ->
  runs_sp T (pre ++ k :: post) g g' K -> runs_sp T (pre ++ post) g g' K.
Proof.
  intros k pre. induction pre as [| j pre IH]; intros post g g' K Hs H; simpl in *.
  - inversion H as [| ? ? ? s' Kk ? K' Hb Hr]; subst. rewrite Hs in Hb.
    apply run_body_skip in Hb as [-> ->]. rewrite merge_back in Hr. exact Hr.
  - inversion H; subst. econstructor; [eassumption |]. apply IH; assumption.
Qed.

End Lin.

(** The fork step, in detail. *)
Lemma step_fork : forall spec cfg a c cfg2,
  config_step spec cfg (EFork a c) cfg2 ->
  exists j rest tid args body t,
    Permutation (all_jobs cfg) (j :: rest) /\
    Permutation (all_jobs cfg2)
      ({| j_jid := j_jid j; j_tid := j_tid j; j_frame := j_frame j;
          j_lstate := j_lstate j; j_body := body |} :: c :: rest) /\
    j_jid j = a /\ head_newjob (j_body j) = Some (tid, args, body) /\
    find_task (c_tasks cfg) tid = Some t /\
    c = mk_child (c_next cfg) t args (merge (j_frame j) (j_lstate j) (c_gstate cfg)) /\
    c_gstate cfg2 = c_gstate cfg /\ c_tasks cfg2 = c_tasks cfg /\ c_next cfg2 = S (c_next cfg).
Proof.
  intros spec cfg a c cfg2 H. inversion H; subst.
  exists j, (jr1 ++ jr2 ++ map fst jw), tid, args, rest, t. aj.
  repeat split; try reflexivity; try assumption.
  - rewrite <- app_assoc. apply Permutation_sym, Permutation_middle.
  - rewrite <- app_assoc, <- app_comm_cons. apply Permutation_sym.
    apply Permutation_cons_app.
    rewrite !(app_assoc jr1 jr2). apply Permutation_cons_app. reflexivity.
Qed.

(** A job that does not act in a complete trace is done. *)
Lemma no_act_skip : forall spec cfg es cfg',
  trace spec cfg es cfg' -> terminal cfg' ->
  forall j, In j (all_jobs cfg) -> ~ acts (j_jid j) es -> j_body j = SKIP.
Proof.
  intros spec cfg es cfg' Htr. induction Htr as [cfg | cfg1 e cfg2 es cfg3 Hstep Htr IH];
    intros Hterm j Hj Hno.
  - destruct Hterm as [Hr Hw]. unfold all_jobs in Hj. rewrite Hr, Hw in Hj. contradiction.
  - pose proof (step_shape _ _ _ _ Hstep) as [_ Hs].
    assert (Hno' : ~ acts (j_jid j) es)
      by (intros [e' [Hin Ha]]; apply Hno; exists e'; split; [right; exact Hin | exact Ha]).
    destruct e as [a | a | a | a b | a | a c].
    + destruct Hs as [k [k' [rest [P1 [P2 [E1 _]]]]]].
      apply (Permutation_in _ P1) in Hj as [<- | Hj].
      * exfalso. apply Hno. exists (ELocal a). split; [left; reflexivity | simpl; congruence].
      * apply IH; [exact Hterm | | exact Hno'].
        apply (Permutation_in _ (Permutation_sym P2)). right. exact Hj.
    + destruct Hs as [k [rest [P1 [E [_ [Hb _]]]]]].
      apply (Permutation_in _ P1) in Hj as [<- | Hj]; [exact Hb |].
      apply IH; [exact Hterm | rewrite E; exact Hj | exact Hno'].
    + destruct Hs as [P _]. apply IH; [exact Hterm | apply (Permutation_in _ P); exact Hj | exact Hno'].
    + destruct Hs as [P _]. apply IH; [exact Hterm | apply (Permutation_in _ P); exact Hj | exact Hno'].
    + destruct Hs as [P _]. apply IH; [exact Hterm | apply (Permutation_in _ P); exact Hj | exact Hno'].
    + destruct Hs as [k [k' [rest [P1 [P2 [E1 _]]]]]].
      apply (Permutation_in _ P1) in Hj as [<- | Hj].
      * exfalso. apply Hno. exists (EFork a c). split; [left; reflexivity | simpl; congruence].
      * apply IH; [exact Hterm | | exact Hno'].
        apply (Permutation_in _ (Permutation_sym P2)). right. right. exact Hj.
Qed.

(** A job id that acts later is a current job or not yet allocated. *)
Lemma act_ids : forall spec cfg es cfg',
  trace spec cfg es cfg' ->
  forall a, acts a es -> In a (jids cfg) \/ (c_next cfg <= a)%nat.
Proof.
  intros spec cfg es cfg' Htr. induction Htr as [cfg | cfg1 e cfg2 es cfg3 Hstep Htr IH];
    intros x [e0 [Hin Ha]]; [contradiction |].
  pose proof (step_shape _ _ _ _ Hstep) as [_ Hs]. unfold jids in *.
  destruct Hin as [He | Hin].
  - subst e0. left. destruct e as [a | a | a | a b | a | a c]; simpl in Ha; try discriminate;
      injection Ha as <-.
    + destruct Hs as [k [k' [rest [P1 [_ [E1 _]]]]]].
      rewrite <- E1. apply in_map. apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity.
    + destruct Hs as [k [k' [rest [P1 [_ [E1 _]]]]]].
      rewrite <- E1. apply in_map. apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity.
  - assert (IH' := IH x (ex_intro _ e0 (conj Hin Ha))).
    destruct e as [a | a | a | a b | a | a c].
    + destruct Hs as [k [k' [rest [P1 [P2 [E1 [E2 [_ [_ [_ [_ En]]]]]]]]]]].
      rewrite En in IH'. destruct IH' as [IH' | IH']; [left | right; exact IH'].
      apply in_map_iff in IH' as [m [<- Hm]]. apply (Permutation_in _ P2) in Hm.
      destruct Hm as [<- | Hm].
      * rewrite E2, <- E1. apply in_map.
        apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity.
      * apply in_map. apply (Permutation_in _ (Permutation_sym P1)). right. exact Hm.
    + destruct Hs as [k [rest [P1 [E [_ [_ [_ En]]]]]]].
      rewrite En, E in IH'. destruct IH' as [IH' | IH']; [left | right; exact IH'].
      apply in_map_iff in IH' as [m [<- Hm]]. apply in_map.
      apply (Permutation_in _ (Permutation_sym P1)). right. exact Hm.
    + destruct Hs as [P [_ En]]. rewrite En in IH'. destruct IH' as [IH' | IH']; [left | right; exact IH'].
      apply in_map_iff in IH' as [m [<- Hm]]. apply in_map. apply (Permutation_in _ (Permutation_sym P)). exact Hm.
    + destruct Hs as [P [_ En]]. rewrite En in IH'. destruct IH' as [IH' | IH']; [left | right; exact IH'].
      apply in_map_iff in IH' as [m [<- Hm]]. apply in_map. apply (Permutation_in _ (Permutation_sym P)). exact Hm.
    + destruct Hs as [P [_ En]]. rewrite En in IH'. destruct IH' as [IH' | IH']; [left | right; exact IH'].
      apply in_map_iff in IH' as [m [<- Hm]]. apply in_map. apply (Permutation_in _ (Permutation_sym P)). exact Hm.
    + destruct Hs as [k [k' [rest [P1 [P2 [E1 [E2 [_ [Ec [_ En]]]]]]]]]].
      rewrite En in IH'. destruct IH' as [IH' | IH']; [| right; apply le_S_n; apply le_S; exact IH'].
      apply in_map_iff in IH' as [m [<- Hm]]. apply (Permutation_in _ P2) in Hm.
      destruct Hm as [<- | [<- | Hm]].
      * left. rewrite E2, <- E1. apply in_map. apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity.
      * right. rewrite Ec. apply le_n.
      * left. apply in_map. apply (Permutation_in _ (Permutation_sym P1)). right. exact Hm.
Qed.

(** [lin] is a linearization of the trace that records its forks: it holds
    the trace's jobs (as created), running them one at a time gives the
    final shared state, and the children each spawns are the trace's. *)
Definition lin_sp (cfg : config) (es : list event) (cfg' : config) (lin : list job)
                  (K : list (job_id * job)) : Prop :=
  Permutation (trace_jobs cfg es) lin /\
  runs_sp (c_tasks cfg) lin (c_gstate cfg) (c_gstate cfg') K /\
  Permutation (map cview K) (map cview (fork_pairs es)).

Lemma cview_child : forall p (n m : nat) t args s,
  cview (p, mk_child n t args s) = cview (p, mk_child m t args s).
Proof. reflexivity. Qed.

(** Part B': the invariant, from any point of a complete trace whose
    actions are contiguous per job ([contiguous_f]). *)
Lemma serial_suffix_sp : forall spec cfg es cfg',
  trace spec cfg es cfg' -> terminal cfg' -> contiguous_f es -> ids_fresh cfg ->
  (exists lin K, lin_sp cfg es cfg' lin K) /\
  (forall j, In j (all_jobs cfg) -> first_act es = Some (j_jid j) ->
     exists lin K, lin_sp cfg es cfg' (j :: lin) K).
Proof.
  intros spec cfg es cfg' Htr.
  induction Htr as [cfg | cfg1 e cfg2 es cfg3 Hstep Htr IH]; intros Hterm Hcont Hfresh.
  - destruct Hterm as [Hr Hw].
    assert (Ha : all_jobs cfg = []) by (unfold all_jobs; rewrite Hr, Hw; reflexivity).
    split.
    + exists [], []. unfold lin_sp, trace_jobs. rewrite Ha. simpl.
      split; [constructor | split; constructor].
    + intros j Hj. rewrite Ha in Hj. contradiction.
  - pose proof (step_fresh _ _ _ _ Hstep Hfresh) as Hfresh2.
    destruct (IH Hterm (contiguous_f_tail _ _ Hcont) Hfresh2) as [IHA IHB].
    pose proof (step_shape _ _ _ _ Hstep) as [HT Hs].
    unfold lin_sp, trace_jobs in IHA, IHB. rewrite HT in IHA, IHB.
    destruct Hfresh as [Hnd Hlt].
    (* for an action of job k, the case where k comes first gives both parts *)
    assert (Fin : forall k, In k (all_jobs cfg1) -> first_act (e :: es) = Some (j_jid k) ->
              (exists lin K, lin_sp cfg1 (e :: es) cfg3 (k :: lin) K) ->
              (exists lin K, lin_sp cfg1 (e :: es) cfg3 lin K) /\
              (forall j, In j (all_jobs cfg1) -> first_act (e :: es) = Some (j_jid j) ->
                 exists lin K, lin_sp cfg1 (e :: es) cfg3 (j :: lin) K)).
    { intros k Hk Hf Hkey. split; [destruct Hkey as [lin [K H]]; exists (k :: lin), K; exact H |].
      intros j Hj Hfj. replace j with k; [exact Hkey |].
      apply (nodup_jid_eq (all_jobs cfg1)); try assumption. congruence. }
    destruct e as [a | a | a | a b | a | a c].
    + (* ELocal: job k steps to k' *)
      destruct Hs as [k [k' [rest [P1 [P2 [E1 [E2 [Ef [Hk [Hst [Eg En]]]]]]]]]]].
      assert (Hk1 : In k (all_jobs cfg1))
        by (apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity).
      assert (Hk2 : In k' (all_jobs cfg2))
        by (apply (Permutation_in _ (Permutation_sym P2)); left; reflexivity).
      apply (Fin k Hk1); [simpl; congruence |].
      unfold lin_sp, trace_jobs. simpl forked. simpl fork_pairs.
      assert (PA : Permutation (all_jobs cfg1 ++ forked es) (k :: rest ++ forked es))
        by (apply (Permutation_app_tail _ P1)).
      assert (PB : Permutation (all_jobs cfg2 ++ forked es) (k' :: rest ++ forked es))
        by (apply (Permutation_app_tail _ P2)).
      destruct (has_act a es) eqn:Hact.
      * (* k acts again: it is next *)
        apply has_act_iff in Hact.
        pose proof (contiguous_f_next _ _ _ Hcont eq_refl Hact) as Hfirst.
        rewrite <- E2 in Hfirst.
        destruct (IHB k' Hk2 Hfirst) as [lin' [K [Pl [Rl Kl]]]].
        rewrite Eg in Rl.
        inversion Rl as [| ? ? ? s'' Kk ? K' Rk' Rrest]; subst.
        rewrite Ef, merge_self in Rk'. rewrite Ef, merge_shadow in Rrest.
        exists lin', (map (fun c => (j_jid k', c)) Kk ++ K'). split; [| split].
        -- eapply Permutation_trans; [exact PA |]. apply perm_skip.
           apply (Permutation_cons_inv (a := k')).
           eapply Permutation_trans; [apply Permutation_sym, PB | exact Pl].
        -- assert (Ej : j_jid k' = j_jid k) by congruence. rewrite Ej.
           econstructor; [eapply run_body_step; [exact Hst | exact Rk'] | exact Rrest].
        -- exact Kl.
      * (* k is done: k' has nothing left *)
        assert (Hno : ~ acts (j_jid k') es)
          by (rewrite E2; intros H; apply has_act_iff in H; rewrite H in Hact; discriminate).
        pose proof (no_act_skip _ _ _ _ Htr Hterm k' Hk2 Hno) as Hsk.
        destruct IHA as [lin' [K [Pl [Rl Kl]]]].
        assert (Hin : In k' lin') by (apply (Permutation_in _ Pl); apply in_or_app; left; exact Hk2).
        apply in_split in Hin as [pre [post ->]].
        apply runs_sp_remove in Rl; [| exact Hsk].
        exists (pre ++ post), K. split; [| split].
        -- eapply Permutation_trans; [exact PA |]. apply perm_skip.
           apply (Permutation_cons_inv (a := k')).
           eapply Permutation_trans; [apply Permutation_sym, PB |].
           eapply Permutation_trans; [exact Pl |]. apply Permutation_sym, Permutation_middle.
        -- change K with (map (fun c => (j_jid k, c)) [] ++ K).
           rewrite Hsk in Hst. econstructor.
           ++ constructor. eapply MS_Step; [exact Hst | apply MS_Refl].
           ++ rewrite <- Eg. exact Rl.
        -- exact Kl.
    + (* ETerm: k terminates *)
      destruct Hs as [k [rest [P1 [E [E1 [Hb [Eg En]]]]]]].
      assert (PA : Permutation (all_jobs cfg1 ++ forked es) (k :: all_jobs cfg2 ++ forked es))
        by (rewrite E; apply (Permutation_app_tail _ P1)).
      unfold lin_sp, trace_jobs. simpl forked. simpl fork_pairs. simpl first_act. split.
      * destruct IHA as [lin' [K [Pl [Rl Kl]]]]. exists (k :: lin'), K. split; [| split].
        -- eapply Permutation_trans; [exact PA |]. apply perm_skip. exact Pl.
        -- apply (runs_sp_insert _ k [] lin'); [exact Hb |]. rewrite <- Eg. exact Rl.
        -- exact Kl.
      * intros j Hj Hfirst.
        apply (Permutation_in _ P1) in Hj as [<- | Hj].
        -- exfalso. apply first_act_acts in Hfirst.
           destruct (act_ids _ _ _ _ Htr _ Hfirst) as [Hi | Hi].
           ++ unfold jids in Hi. rewrite E in Hi.
              apply (Permutation_NoDup (perm_jids _ _ P1)) in Hnd.
              apply NoDup_cons_iff in Hnd as [Hnin _]. exact (Hnin Hi).
           ++ rewrite En in Hi.
              assert (j_jid k < c_next cfg1)%nat by
                (apply Hlt; apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity).
              lia.
        -- rewrite <- E in Hj. destruct (IHB j Hj Hfirst) as [lin' [K [Pl [Rl Kl]]]].
           exists (k :: lin'), K. split; [| split].
           ++ eapply Permutation_trans; [exact PA |].
              eapply Permutation_trans; [apply perm_skip; exact Pl |]. apply perm_swap.
           ++ apply (runs_sp_insert _ k [j] lin'); [exact Hb |]. rewrite <- Eg. exact Rl.
           ++ exact Kl.
    + (* EWaitNew *)
      destruct Hs as [P [Eg En]].
      assert (PA : Permutation (all_jobs cfg1 ++ forked es) (all_jobs cfg2 ++ forked es))
        by (apply Permutation_app_tail, P).
      unfold lin_sp, trace_jobs. simpl forked. simpl fork_pairs. simpl first_act. rewrite Eg in IHA, IHB.
      split.
      * destruct IHA as [lin' [K [Pl R]]]. exists lin', K. split; [eapply Permutation_trans; eassumption | exact R].
      * intros j Hj Hfirst. destruct (IHB j (Permutation_in _ P Hj) Hfirst) as [lin' [K [Pl R]]].
        exists lin', K. split; [eapply Permutation_trans; eassumption | exact R].
    + (* EDepElim *)
      destruct Hs as [P [Eg En]].
      assert (PA : Permutation (all_jobs cfg1 ++ forked es) (all_jobs cfg2 ++ forked es))
        by (apply Permutation_app_tail, P).
      unfold lin_sp, trace_jobs. simpl forked. simpl fork_pairs. simpl first_act. rewrite Eg in IHA, IHB.
      split.
      * destruct IHA as [lin' [K [Pl R]]]. exists lin', K. split; [eapply Permutation_trans; eassumption | exact R].
      * intros j Hj Hfirst. destruct (IHB j (Permutation_in _ P Hj) Hfirst) as [lin' [K [Pl R]]].
        exists lin', K. split; [eapply Permutation_trans; eassumption | exact R].
    + (* EFinish *)
      destruct Hs as [P [Eg En]].
      assert (PA : Permutation (all_jobs cfg1 ++ forked es) (all_jobs cfg2 ++ forked es))
        by (apply Permutation_app_tail, P).
      unfold lin_sp, trace_jobs. simpl forked. simpl fork_pairs. simpl first_act. rewrite Eg in IHA, IHB.
      split.
      * destruct IHA as [lin' [K [Pl R]]]. exists lin', K. split; [eapply Permutation_trans; eassumption | exact R].
      * intros j Hj Hfirst. destruct (IHB j (Permutation_in _ P Hj) Hfirst) as [lin' [K [Pl R]]].
        exists lin', K. split; [eapply Permutation_trans; eassumption | exact R].
    + (* EFork: k forks c and continues as k' *)
      clear Hs.
      destruct (step_fork _ _ _ _ _ Hstep)
        as [k [rest [tid [args [body [t [P1 [P2 [E1 [Hh [Ht [Ec [Eg [_ En]]]]]]]]]]]]]].
      set (k' := {| j_jid := j_jid k; j_tid := j_tid k; j_frame := j_frame k;
                    j_lstate := j_lstate k; j_body := body |}) in *.
      set (s1 := merge (j_frame k) (j_lstate k) (c_gstate cfg1)) in *.
      set (c0 := mk_child 0%nat t args s1).
      assert (Hcv : cview (a, c) = cview (j_jid k, c0)) by (rewrite Ec, E1; reflexivity).
      assert (Hk1 : In k (all_jobs cfg1))
        by (apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity).
      assert (Hk2 : In k' (all_jobs cfg2))
        by (apply (Permutation_in _ (Permutation_sym P2)); left; reflexivity).
      apply (Fin k Hk1); [simpl; congruence |].
      unfold lin_sp, trace_jobs. simpl forked. simpl fork_pairs.
      assert (PA : Permutation (all_jobs cfg1 ++ c :: forked es) (k :: rest ++ c :: forked es))
        by (apply (Permutation_app_tail _ P1)).
      assert (PB : Permutation (all_jobs cfg2 ++ forked es) (k' :: c :: rest ++ forked es))
        by (apply (Permutation_app_tail _ P2)).
      assert (PC : Permutation (rest ++ c :: forked es) (c :: rest ++ forked es))
        by (apply Permutation_sym, Permutation_middle).
      destruct (has_act a es) eqn:Hact.
      * (* k acts again: it is next *)
        apply has_act_iff in Hact.
        pose proof (contiguous_f_next _ _ _ Hcont eq_refl Hact) as Hfirst.
        assert (Hf' : first_act es = Some (j_jid k')) by (simpl; congruence).
        destruct (IHB k' Hk2 Hf') as [lin' [K [Pl [Rl Kl]]]].
        rewrite Eg in Rl.
        inversion Rl as [| ? ? ? s'' Kk ? K' Rk' Rrest]; subst. simpl in Rk', Rrest, Kl.
        exists lin', ((j_jid k, c0) :: map (fun c => (j_jid k, c)) Kk ++ K'). split; [| split].
        -- eapply Permutation_trans; [exact PA |]. apply perm_skip.
           eapply Permutation_trans; [exact PC |].
           apply (Permutation_cons_inv (a := k')).
           eapply Permutation_trans; [apply Permutation_sym, PB | exact Pl].
        -- change ((j_jid k, c0) :: map (fun c => (j_jid k, c)) Kk ++ K')
             with (map (fun c => (j_jid k, c)) (c0 :: Kk) ++ K').
           econstructor; [| exact Rrest].
           econstructor; [apply MS_Refl | exact Hh | exact Ht | exact Rk'].
        -- simpl. rewrite Hcv. apply perm_skip. exact Kl.
      * (* k is done: the rest of its body is SKIP *)
        assert (Hno : ~ acts (j_jid k') es).
        { simpl. rewrite E1. intros H. apply has_act_iff in H. rewrite H in Hact. discriminate. }
        pose proof (no_act_skip _ _ _ _ Htr Hterm k' Hk2 Hno) as Hsk. simpl in Hsk.
        destruct IHA as [lin' [K [Pl [Rl Kl]]]].
        assert (Hin : In k' lin') by (apply (Permutation_in _ Pl); apply in_or_app; left; exact Hk2).
        apply in_split in Hin as [pre [post ->]].
        apply runs_sp_remove in Rl; [| exact Hsk].
        exists (pre ++ post), ((j_jid k, c0) :: K). split; [| split].
        -- eapply Permutation_trans; [exact PA |]. apply perm_skip.
           eapply Permutation_trans; [exact PC |].
           apply (Permutation_cons_inv (a := k')).
           eapply Permutation_trans; [apply Permutation_sym, PB |].
           eapply Permutation_trans; [exact Pl |]. apply Permutation_sym, Permutation_middle.
        -- change ((j_jid k, c0) :: K) with (map (fun c => (j_jid k, c)) [c0] ++ K).
           econstructor.
           ++ econstructor; [apply MS_Refl | exact Hh | exact Ht |].
              rewrite Hsk. constructor. apply MS_Refl.
           ++ unfold s1. rewrite merge_back, <- Eg. exact Rl.
        -- simpl. rewrite Hcv. apply perm_skip. exact Kl.
Qed.

(** Linearization, recording forks: the jobs of a complete trace whose
    actions are contiguous per job, run one at a time in some order,
    produce its final shared state and spawn exactly its forked jobs. *)
Theorem linearization_sp : forall spec cfg es cfg',
  complete_trace spec cfg es cfg' -> contiguous_f es -> ids_fresh cfg ->
  exists lin K, lin_sp cfg es cfg' lin K.
Proof.
  intros spec cfg es cfg' [Htr Hterm] Hc Hf.
  exact (proj1 (serial_suffix_sp _ _ _ _ Htr Hterm Hc Hf)).
Qed.

(* ================================================================= *)
(** * 5. Executions Are Pre-order Runs *)
(* ================================================================= *)

Section Exec.
Variable spec : sched_spec.
Variable before : job -> job -> Prop.
Hypothesis before_jid : forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' ->
  before a b -> before a' b'.
Hypothesis dep_same : forall a a' b b', same a a' -> same b b' ->
  sp_dep spec a b = sp_dep spec a' b'.
Variable G : is_global.
Variable nb : task_id -> ncb.
Hypothesis Hvalid : forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t').
Hypothesis Hstable : forall tx ta tb φax φbx φba,
  sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx -> sp_cond spec tb ta = Some φba ->
  stable3 (nb tx) (nb ta) (nb tb) φax φbx φba.

(** (B'+C') A complete execution from a single initial job [j0], under
    (S+), (D+) and (P), is a pre-order run of [j0] ending in its final
    state.  The hypotheses are those of [program_order_ncb], with (D)
    strengthened to (D+); U ranges over all jobs of the trace. *)
Theorem trace_pre_run : forall cfg es cfg' B j0,
  c_running cfg = [j0] -> c_waiting cfg = [] ->
  trace spec cfg es cfg' -> terminal cfg' -> contiguous_f es -> ids_fresh cfg ->
  blk spec [] cfg es cfg' B -> waits_complete spec before B ->
  let U := trace_jobs cfg es in
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  (forall a b, In a U -> In b U -> indep_s spec a b -> comm_sp (c_tasks cfg) a b) ->
  (forall x a c s s', In x U -> In a U -> In c U -> indep_s spec x a -> runs_seq [x] s s' ->
     (cond_s spec a c s -> cond_s spec a c s') /\ (cond_s spec c a s -> cond_s spec c a s')) ->
  (forall j s, In j U -> exists s', runs_seq [j] s s') ->
  (forall L, preorder (forks_of es) j0 L -> StronglySorted before L) ->
  exists L, pre_run (c_tasks cfg) j0 (c_gstate cfg) (c_gstate cfg') L.
Admitted.

(** The execution ends where the sequential run does: (A2) is gone. *)
Theorem exec_dfs_sp : forall cfg es cfg' B j0 gs kids,
  c_running cfg = [j0] -> c_waiting cfg = [] ->
  trace spec cfg es cfg' -> terminal cfg' -> contiguous_f es -> ids_fresh cfg ->
  blk spec [] cfg es cfg' B -> waits_complete spec before B ->
  let U := trace_jobs cfg es in
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  (forall a b, In a U -> In b U -> indep_s spec a b -> comm_sp (c_tasks cfg) a b) ->
  (forall x a c s s', In x U -> In a U -> In c U -> indep_s spec x a -> runs_seq [x] s s' ->
     (cond_s spec a c s -> cond_s spec a c s') /\ (cond_s spec c a s -> cond_s spec c a s')) ->
  (forall j s, In j U -> exists s', runs_seq [j] s s') ->
  (forall L, preorder (forks_of es) j0 L -> StronglySorted before L) ->
  forall w, of_task (c_tasks cfg) w j0 -> spawn_ok_all (c_tasks cfg) w ->
  dfs_free (c_tasks cfg) j0 (c_gstate cfg) gs kids ->
  c_gstate cfg' = gs.
Proof.
  intros cfg es cfg' B j0 gs kids Hr Hw Htr Hterm Hc Hf HB Hwc U Hncb Hcomm Hpres Htot Hpre
    w Hot Hsp Hdff.
  edestruct trace_pre_run as [L R1]; [exact Hr | exact Hw | exact Htr | exact Hterm | exact Hc
    | exact Hf | exact HB | exact Hwc | exact Hncb | exact Hcomm | exact Hpres | exact Htot
    | exact Hpre |].
  pose proof (dfs_pre_run _ _ _ _ _ Hdff w Hot Hsp) as R2.
  exact (proj1 (pre_run_unique _ _ _ _ _ _ _ R1 R2)).
Qed.

End Exec.

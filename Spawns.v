(** Spawns.v -- Scoping (A2) away (option (a); proofs not done yet)

    [dfs_program_order] (Sequential.v) assumes (A2): the execution's jobs,
    in program order, are the jobs of the sequential run, with the same
    by-value arguments.  This file states what replaces it, with the
    proofs that are not done yet [Admitted], so that the statements
    type-check and compose.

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
(** * 4. Executions Are Pre-order Runs *)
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

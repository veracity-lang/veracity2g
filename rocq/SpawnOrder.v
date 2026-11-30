(** SpawnOrder.v -- Program Order, Recording Forks (Part 2 of trace_pre_run)

    ProgramOrder.v records each job at its first local step ([blk]).  To
    keep track of what jobs spawn, a job is recorded here at its first
    action, a local step or a fork ([blk_f]): a job whose body is only
    newJobs takes no local step but spawns, and a fork copies its
    arguments from the shared state at that point.

    The facts that the sorting proof needs at each recorded job carry over
    ([facts_snapshot_f]).  A job whose first action is a fork has no
    commutativity entry (an NCB body contains no newJob), so it has
    overtaken nothing ([over_ok]) and every job that precedes it in
    program order and runs later is independent of it. *)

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

Open Scope list_scope.

(* ================================================================= *)
(** * 1. Jobs Overtake Only Under an Entry *)
(* ================================================================= *)

Ltac in_app' :=
  repeat match goal with
  | H : In _ (_ ++ _) |- _ => apply in_app_or in H; destruct H as [H | H]
  | H : In _ (_ :: _) |- _ => destruct H as [H | H]
  | H : _ = _ \/ In _ _ |- _ => destruct H as [H | H]
  | H : In _ (map fst (_ ++ _)) |- _ => rewrite map_app in H
  | H : In _ (map fst (_ :: _)) |- _ => simpl in H
  end.

Section Over.
Variable spec : sched_spec.

(** A job with a non-empty overtaken set has a commutativity entry. *)
Definition over_ok (cfg : config) : Prop :=
  forall j, In j (all_jobs cfg) -> c_over cfg (j_jid j) <> [] ->
  exists t φ, sp_cond spec (j_tid j) t = Some φ.


Lemma upd_over_ne : forall ov k v k', k' <> k -> upd_over ov k v k' = ov k'.
Proof. intros ov k v k' H. unfold upd_over. apply Nat.eqb_neq in H. rewrite H. reflexivity. Qed.

Lemma upd_over_eq : forall ov k v, upd_over ov k v k = v.
Proof. intros. unfold upd_over. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma step_over_ok : forall cfg e cfg2, config_step spec cfg e cfg2 -> ids_fresh cfg ->
  over_ok cfg -> over_ok cfg2.
Proof.
  intros cfg e cfg2 H [Hnd Hlt] Hok. unfold over_ok, all_jobs in *.
  destruct H; simpl in *; intros x Hx Hne; repeat rewrite map_app in *; simpl in *.
  - (* Local: the stepping job's set is cleared *)
    destruct (Nat.eq_dec (j_jid x) (j_jid j)) as [E | E].
    + rewrite E, upd_over_eq in Hne. contradiction.
    + rewrite upd_over_ne in Hne by exact E. apply Hok; [| exact Hne].
      in_app'; try (subst x; simpl in E; contradiction); auto 20 using in_or_app, in_eq, in_cons.
  - apply Hok; [| exact Hne]. in_app'; auto 20 using in_or_app, in_eq, in_cons.
  - apply Hok; [| exact Hne]. in_app'; try (subst x); simpl in *; auto 20 using in_or_app, in_eq, in_cons.
  - (* DepElim *)
    destruct (Nat.eq_dec (j_jid x) (j_jid j)) as [E | E].
    + assert (Hxj : x = j).
      { assert (Hnd0 : NoDup (map j_jid (jr ++ map fst jw1 ++ j :: map fst jw2)))
          by (rewrite !map_app; simpl; try rewrite map_app; exact Hnd).
        apply (nodup_jid_eq (jr ++ map fst jw1 ++ j :: map fst jw2)); [exact Hnd0 | | | exact E].
        - in_app'; try (subst x); simpl in *; auto 20 using in_or_app, in_eq, in_cons.
        - auto 20 using in_or_app, in_eq, in_cons. }
      subst x. rewrite upd_over_eq in Hne.
      destruct H0 as [[_ ->] | [j2 [φ [_ [_ [Hφ [_ _]]]]]]].
      * apply (Hok j); [auto 20 using in_or_app, in_eq, in_cons | exact Hne].
      * exists (j_tid j2), φ. exact Hφ.
    + rewrite upd_over_ne in Hne by exact E. apply Hok; [| exact Hne].
      in_app'; try (subst x; simpl in *); try contradiction; auto 20 using in_or_app, in_eq, in_cons.
  - apply Hok; [| exact Hne]. in_app'; try (subst x); simpl in *; auto 20 using in_or_app, in_eq, in_cons.
  - (* Fork: the new job's set is empty *)
    destruct (Nat.eq_dec (j_jid x) n) as [E | E].
    + rewrite E, upd_over_eq in Hne. contradiction.
    + rewrite upd_over_ne in Hne by exact E.
      in_app'; try (subst x; simpl in *); try (exfalso; apply E; reflexivity);
        apply Hok; try exact Hne; auto 20 using in_or_app, in_eq, in_cons.
Qed.

End Over.

(* ================================================================= *)
(** * 2. Recording Each Job at Its First Action *)
(* ================================================================= *)

Section BlocksF.
Variable spec : sched_spec.

(** [blk_f S cfg es cfg' B]: as [blk], but a job is recorded at its first
    action, a local step or a fork. *)
Inductive blk_f : list job_id -> config -> list event -> config -> list (job * config) -> Prop :=
  | bf_nil : forall S cfg, blk_f S cfg [] cfg []
  | bf_new : forall S cfg j e cfg2 es cfg' B,
      config_step spec cfg e cfg2 -> actor e = Some (j_jid j) -> In j (c_running cfg) ->
      ~ In (j_jid j) S -> blk_f (j_jid j :: S) cfg2 es cfg' B ->
      blk_f S cfg (e :: es) cfg' ((j, cfg) :: B)
  | bf_old : forall S cfg e cfg2 es cfg' B,
      config_step spec cfg e cfg2 -> (forall a, actor e = Some a -> In a S) ->
      blk_f S cfg2 es cfg' B -> blk_f S cfg (e :: es) cfg' B.

Lemma blk_f_trace : forall S cfg es cfg' B, blk_f S cfg es cfg' B -> trace spec cfg es cfg'.
Proof. intros S cfg es cfg' B H. induction H; econstructor; eassumption. Qed.

(** The job that acts is running. *)
Lemma actor_running : forall cfg e cfg2 a, config_step spec cfg e cfg2 -> actor e = Some a ->
  exists j, In j (c_running cfg) /\ j_jid j = a.
Proof.
  intros cfg e cfg2 a H Ha. destruct H; simpl in Ha; try discriminate; injection Ha as <-;
    exists j; split; try reflexivity; apply in_or_app; right; left; reflexivity.
Qed.

Lemma blk_f_exists : forall cfg es cfg', trace spec cfg es cfg' ->
  forall S, exists B, blk_f S cfg es cfg' B.
Proof.
  intros cfg es cfg' H. induction H as [cfg | cfg1 e cfg2 es cfg3 Hstep Htr IH]; intros S.
  - exists []. constructor.
  - destruct (actor e) as [a |] eqn:Ea.
    + destruct (in_dec Nat.eq_dec a S) as [Hin | Hnin].
      * destruct (IH S) as [B HB]. exists B. apply (bf_old S cfg1 _ cfg2); [exact Hstep | | exact HB].
        intros a' Ha'. rewrite Ea in Ha'. injection Ha' as <-. exact Hin.
      * destruct (actor_running _ _ _ _ Hstep Ea) as [j [Hj Ej]]. subst a.
        destruct (IH (j_jid j :: S)) as [B HB].
        exists ((j, cfg1) :: B). apply (bf_new S cfg1 j e cfg2); assumption.
    + destruct (IH S) as [B HB]. exists B. apply (bf_old S cfg1 _ cfg2); [exact Hstep | | exact HB].
      intros a' Ha'. rewrite Ea in Ha'. discriminate.
Qed.

Lemma blk_f_ids : forall S cfg es cfg' B, blk_f S cfg es cfg' B ->
  forall y c, In (y, c) B -> ~ In (j_jid y) S /\ acts (j_jid y) es.
Proof.
  intros S cfg es cfg' B H. induction H as [| S cfg j e cfg2 es cfg' B Hstep Ha Hj HjS H IH
                                            | S cfg e cfg2 es cfg' B Hstep He H IH];
    intros y c Hin; [contradiction | |].
  - destruct Hin as [Hin | Hin].
    + injection Hin as <- <-. split; [exact HjS | exists e; split; [left; reflexivity | exact Ha]].
    + destruct (IH y c Hin) as [H1 [e' [H2 H3]]].
      split; [intros Hy; apply H1; right; exact Hy | exists e'; split; [right; exact H2 | exact H3]].
  - destruct (IH y c Hin) as [H1 [e' [H2 H3]]].
    split; [exact H1 | exists e'; split; [right; exact H2 | exact H3]].
Qed.

Lemma blk_f_nodup : forall S cfg es cfg' B, blk_f S cfg es cfg' B ->
  NoDup (map (fun x => j_jid (fst x)) B).
Proof.
  intros S cfg es cfg' B H.
  induction H as [S cfg | S cfg j e cfg2 es cfg' B Hstep Ha Hj HjS H IH | S cfg e cfg2 es cfg' B Hstep He H IH];
    [constructor | | exact IH].
  simpl. constructor; [| exact IH]. intros Hin. apply in_map_iff in Hin as [[y c] [Ey Hy]]. simpl in Ey.
  destruct (blk_f_ids _ _ _ _ _ H y c Hy) as [Hn _]. apply Hn. left. exact (eq_sym Ey).
Qed.

(** A step keeps, unchanged, every job that does not act or terminate. *)
Lemma step_keeps_exact : forall cfg e cfg2, config_step spec cfg e cfg2 ->
  forall k, In k (all_jobs cfg) -> actor e <> Some (j_jid k) ->
  (forall a, e = ETerm a -> j_jid k <> a) -> In k (all_jobs cfg2).
Proof.
  intros cfg e cfg2 H k Hk HA HT. unfold all_jobs in *.
  destruct H; simpl in *; repeat rewrite map_app in *; simpl in *.
  - assert (k <> j) by (intros ->; exact (HA eq_refl)).
    in_app'; try (subst; contradiction); auto 20 using in_or_app, in_eq, in_cons.
  - assert (k <> j) by (intros ->; exact (HT _ eq_refl eq_refl)).
    in_app'; try (subst; contradiction); auto 20 using in_or_app, in_eq, in_cons.
  - in_app'; subst; auto 20 using in_or_app, in_eq, in_cons.
  - in_app'; subst; auto 20 using in_or_app, in_eq, in_cons.
  - in_app'; subst; auto 20 using in_or_app, in_eq, in_cons.
  - assert (k <> j) by (intros ->; exact (HA eq_refl)).
    in_app'; try (subst; contradiction); auto 20 using in_or_app, in_eq, in_cons.
Qed.

(** A job that acts first later is, in every earlier configuration, the
    same record as at its first action. *)
Lemma blk_f_views : forall S cfg es cfg' B, blk_f S cfg es cfg' B -> ids_fresh cfg ->
  forall y c, In (y, c) B -> forall y0, In y0 (all_jobs cfg) -> j_jid y0 = j_jid y -> y0 = y.
Proof.
  intros S cfg es cfg' B H. induction H as [| S cfg j e cfg2 es cfg' B Hstep Ha Hj HjS H IH
                                            | S cfg e cfg2 es cfg' B Hstep He H IH];
    intros Hfresh y c Hin y0 Hy0 Ey; [contradiction | |].
  - destruct Hin as [Hin | Hin].
    + injection Hin as <- <-.
      apply (nodup_jid_eq (all_jobs cfg)); [exact (proj1 Hfresh) | exact Hy0 | | exact Ey].
      unfold all_jobs. apply in_or_app. left. exact Hj.
    + destruct (blk_f_ids _ _ _ _ _ H y c Hin) as [Hn _].
      apply (IH (step_fresh _ _ _ _ Hstep Hfresh) y c Hin y0); [| exact Ey].
      apply (step_keeps_exact _ _ _ Hstep y0 Hy0).
      * rewrite Ha. intros E. injection E as E. apply Hn. left. congruence.
      * intros a Ea. subst e. discriminate Ha.
  - destruct (blk_f_ids _ _ _ _ _ H y c Hin) as [Hn Hl].
    destruct Hfresh as [Hnd Hlt].
    apply (IH (step_fresh _ _ _ _ Hstep (conj Hnd Hlt)) y c Hin y0); [| exact Ey].
    apply (step_keeps_exact _ _ _ Hstep y0 Hy0).
    + intros Ea. apply Hn. rewrite <- Ey. exact (He _ Ea).
    + intros a Ea Eb. subst e.
      pose proof (step_shape _ _ _ _ Hstep) as [_ [k [rest [P1 [E [E1 [_ [_ En]]]]]]]].
      destruct (act_ids _ _ _ _ (blk_f_trace _ _ _ _ _ H) _ Hl) as [Hi | Hi].
      * unfold jids in Hi. rewrite E in Hi.
        assert (y0 = k).
        { apply (nodup_jid_eq (all_jobs cfg)); [exact Hnd | exact Hy0 | | congruence].
          apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity. }
        subst y0. apply (Permutation_NoDup (perm_jids _ _ P1)) in Hnd.
        apply NoDup_cons_iff in Hnd as [Hnin _]. apply Hnin. rewrite Ey. exact Hi.
      * rewrite En in Hi. assert (j_jid y0 < c_next cfg)%nat by (apply Hlt; exact Hy0). lia.
Qed.

Lemma blk_f_suffix : forall S cfg es cfg' B, blk_f S cfg es cfg' B -> ids_fresh cfg -> over_ok spec cfg ->
  forall pre p c post, B = pre ++ (p, c) :: post ->
  ids_fresh c /\ over_ok spec c /\
  (exists e cfg2, config_step spec c e cfg2 /\ actor e = Some (j_jid p)) /\
  In p (c_running c) /\ exists S' es', blk_f S' c es' cfg' ((p, c) :: post).
Proof.
  intros S cfg es cfg' B H. induction H as [| S cfg j e cfg2 es cfg' B Hstep Ha Hj HjS H IH
                                            | S cfg e cfg2 es cfg' B Hstep He H IH];
    intros Hfresh Hok pre p c post E.
  - destruct pre; discriminate E.
  - destruct pre as [| x pre]; simpl in E.
    + inversion E; subst. split; [exact Hfresh | split; [exact Hok | split; [exists e, cfg2; split; assumption | split; [exact Hj |]]]].
      exists S, (e :: es). apply (bf_new S c p e cfg2); assumption.
    + inversion E; subst.
      exact (IH (step_fresh _ _ _ _ Hstep Hfresh) (step_over_ok _ _ _ _ Hstep Hfresh Hok) pre p c post eq_refl).
  - exact (IH (step_fresh _ _ _ _ Hstep Hfresh) (step_over_ok _ _ _ _ Hstep Hfresh Hok) pre p c post E).
Qed.

End BlocksF.

(* ================================================================= *)
(** * 3. The Facts at Each First Action *)
(* ================================================================= *)

Section FactsF.
Variable spec : sched_spec.
Variable before : job -> job -> Prop.
Hypothesis before_jid : forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' ->
  before a b -> before a' b'.
Hypothesis dep_same : forall a a' b b', same a a' -> same b b' ->
  sp_dep spec a b = sp_dep spec a' b'.

(** A job that has nothing overtaken passes the re-check trivially. *)
Lemma still_ok_none : forall g j others jw ov, ov (j_jid j) = [] -> still_ok spec g j others jw ov.
Proof.
  intros g j others jw ov E. split.
  - intros j2 _ Hin. rewrite E in Hin. contradiction.
  - left. intros j2 _ Hin. rewrite E in Hin. contradiction.
Qed.

(** The facts at each first action.  [Hnofork]: a job with a
    commutativity entry does not fork (it runs an NCB). *)
Lemma facts_snapshot_f : forall B, waits_complete spec before B ->
  forall S cfg es cfg', blk_f spec S cfg es cfg' B -> ids_fresh cfg -> over_ok spec cfg ->
  (forall p t φ, In p (map fst B) -> sp_cond spec (j_tid p) t = Some φ -> head_newjob (j_body p) = None) ->
  forall pre p c post, B = pre ++ (p, c) :: post ->
  facts_at before (indep_s spec) (cond_s spec) p (map fst post) (c_gstate c).
Proof.
  intros B Hwc S cfg es cfg' HB Hfresh Hok Hnofork pre p c post E.
  destruct (blk_f_suffix _ _ _ _ _ _ HB Hfresh Hok pre p c post E)
    as [Hfc [Hokc [[e [cfg2 [Hstep Ha]]] [Hp [S' [es' Hsuf]]]]]].
  pose proof (blk_f_nodup _ _ _ _ _ _ Hsuf) as Hnd. simpl in Hnd.
  apply NoDup_cons_iff in Hnd as [Hpn Hnd].
  assert (Hview : forall y c' y0, In (y, c') post -> In y0 (all_jobs c) -> j_jid y0 = j_jid y -> same y0 y).
  { intros y c' y0 Hy Hy0 Ey.
    rewrite (blk_f_views _ _ _ _ _ _ Hsuf Hfc y c' (or_intror Hy) y0 Hy0 Ey). apply same_refl. }
  assert (HpB : In p (map fst B)) by (rewrite E, map_app; apply in_or_app; right; left; reflexivity).
  destruct e as [a | a | a | a b | a | a ch]; simpl in Ha; try discriminate; injection Ha as Ha; subst a.
  - (* first action is a local step: SC_Local's re-check *)
    destruct (local_still_ok _ _ _ _ Hstep Hp Hfc) as [jr1 [jr2 [Erun Okc]]].
    exact (facts_core spec before before_jid dep_same p c post jr1 jr2 Hfc Hp Erun Okc Hnd Hpn Hview
             (Hwc pre p c post E)).
  - (* first action is a fork: p has no entry, so it overtook nothing *)
    apply in_split in Hp as Hsplit. destruct Hsplit as [jr1 [jr2 Erun]].
    assert (Hov : c_over c (j_jid p) = []).
    { destruct (c_over c (j_jid p)) as [| x xs] eqn:Eo; [reflexivity | exfalso].
      assert (Hpc : In p (all_jobs c)) by (unfold all_jobs; apply in_or_app; left; exact Hp).
      destruct (Hokc p Hpc ltac:(rewrite Eo; discriminate)) as [t [φ Hφ]].
      pose proof (Hnofork p t φ HpB Hφ) as Hn.
      destruct (step_fork _ _ _ _ _ Hstep) as [k [rest [tid [args [body [tk [P1 [_ [Ek [Hh _]]]]]]]]]].
      assert (k = p).
      { apply (nodup_jid_eq (all_jobs c)); [exact (proj1 Hfc) | | exact Hpc | exact Ek].
        apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity. }
      subst k. rewrite Hn in Hh. discriminate. }
    exact (facts_core spec before before_jid dep_same p c post jr1 jr2 Hfc Hp Erun
             (still_ok_none _ _ _ _ _ Hov) Hnd Hpn Hview (Hwc pre p c post E)).
Qed.

End FactsF.

(* ================================================================= *)
(** * 4. Runs in First-Action Order Record the Trace's Forks *)
(* ================================================================= *)

Section ChainF.
Variable T : task_list.

(** One step of k, then the rest of k as a block. *)
Lemma sp_after_step : forall k k' g s' K, j_frame k' = j_frame k -> j_jid k' = j_jid k ->
  ⟨ j_body k , merge (j_frame k) (j_lstate k) g ⟩ ↝ ⟨ j_body k' , j_lstate k' ⟩ ->
  runs_sp T [k'] (merge (j_frame k) g (j_lstate k')) s' K -> runs_sp T [k] g s' K.
Proof.
  intros k k' g s' K Hf Hj Hst R.
  inversion R as [| ? ? ? s'' Kk ? K' Rk Rn]; subst. inversion Rn; subst.
  rewrite Hf, merge_self in Rk. rewrite Hf, merge_shadow. rewrite Hj.
  econstructor; [eapply run_body_step; [exact Hst | exact Rk] | constructor].
Qed.

Lemma sp_last_step : forall k k' g, j_frame k' = j_frame k ->
  ⟨ j_body k , merge (j_frame k) (j_lstate k) g ⟩ ↝ ⟨ j_body k' , j_lstate k' ⟩ ->
  j_body k' = SKIP -> runs_sp T [k] g (merge (j_frame k) g (j_lstate k')) [].
Proof.
  intros k k' g Hf Hst Hsk. change (@nil (job_id * job)) with (map (fun c : job => (j_jid k, c)) [] ++ (@nil (job_id * job))).
  econstructor; [| constructor]. constructor. eapply MS_Step; [exact Hst |]. rewrite Hsk. apply MS_Refl.
Qed.

Definition after_fork (k : job) (body : cmd) : job :=
  {| j_jid := j_jid k; j_tid := j_tid k; j_frame := j_frame k;
     j_lstate := j_lstate k; j_body := body |}.

(** A fork of k, then the rest of k as a block. *)
Lemma sp_after_fork : forall k body tid args t g s' K,
  head_newjob (j_body k) = Some (tid, args, body) -> find_task T tid = Some t ->
  runs_sp T [after_fork k body] g s' K ->
  runs_sp T [k] g s' ((j_jid k, mk_child 0%nat t args (merge (j_frame k) (j_lstate k) g)) :: K).
Proof.
  intros k body tid args t g s' K Hh Ht R.
  inversion R as [| ? ? ? s'' Kk ? K' Rk Rn]; subst. simpl in Rk, Rn |- *.
  change ((j_jid k, mk_child 0%nat t args (merge (j_frame k) (j_lstate k) g))
            :: map (fun c => (j_jid k, c)) Kk ++ K')
    with (map (fun c => (j_jid k, c)) (mk_child 0%nat t args (merge (j_frame k) (j_lstate k) g) :: Kk) ++ K').
  econstructor; [| exact Rn]. econstructor; [apply MS_Refl | exact Hh | exact Ht | exact Rk].
Qed.

Lemma sp_last_fork : forall k tid args t g,
  head_newjob (j_body k) = Some (tid, args, SKIP) -> find_task T tid = Some t ->
  runs_sp T [k] g g [(j_jid k, mk_child 0%nat t args (merge (j_frame k) (j_lstate k) g))].
Proof.
  intros k tid args t g Hh Ht.
  change [(j_jid k, mk_child 0%nat t args (merge (j_frame k) (j_lstate k) g))]
    with (map (fun c => (j_jid k, c)) [mk_child 0%nat t args (merge (j_frame k) (j_lstate k) g)] ++ []).
  econstructor.
  - econstructor; [apply MS_Refl | exact Hh | exact Ht | constructor; apply MS_Refl].
  - rewrite merge_back. constructor.
Qed.

(** Each recorded job, run as a block from the state at its first action,
    with the children it records; together they record the trace's forks
    in order. *)
Inductive chain_sp (cfg' : config) : list (job * config) -> list (job_id * job) -> Prop :=
  | chs_nil : chain_sp cfg' [] []
  | chs_cons : forall p c B Kb K,
      runs_sp T [p] (c_gstate c) (next_state B cfg') Kb -> chain_sp cfg' B K ->
      chain_sp cfg' ((p, c) :: B) (Kb ++ K).

Lemma runs_sp_app : forall l1 l2 g g1 g2 K1 K2,
  runs_sp T l1 g g1 K1 -> runs_sp T l2 g1 g2 K2 -> runs_sp T (l1 ++ l2) g g2 (K1 ++ K2).
Proof.
  intros l1 l2 g g1 g2 K1 K2 H. revert l2 g2 K2.
  induction H as [g | j js g0 s' K g2' K' Rb Rs IH]; intros l2 g2 K2 H2; simpl; [exact H2 |].
  rewrite <- app_assoc. econstructor; [exact Rb | exact (IH _ _ _ H2)].
Qed.

Lemma chain_sp_runs : forall cfg' B K, chain_sp cfg' B K ->
  runs_sp T (map fst B) (next_state B cfg') (c_gstate cfg') K.
Proof.
  intros cfg' B K H. induction H as [| p c B Kb K R H IH]; simpl; [constructor |].
  exact (runs_sp_app [p] (map fst B) _ _ _ _ _ R IH).
Qed.

Definition only_current_f (S : list job_id) (es : list event) : Prop :=
  forall a, In a S -> acts a es -> first_act es = Some a.

Lemma acts_cons : forall a e es, acts a es -> acts a (e :: es).
Proof. intros a e es [e' [H1 H2]]. exists e'. split; [right; exact H1 | exact H2]. Qed.

(** A step that is not an action changes neither the shared state nor the
    forks. *)
Lemma nonact_state : forall spec cfg e cfg2 es, config_step spec cfg e cfg2 -> actor e = None ->
  c_gstate cfg2 = c_gstate cfg /\ fork_pairs (e :: es) = fork_pairs es.
Proof. intros spec cfg e cfg2 es H Ha. destruct H; simpl in *; try discriminate; split; reflexivity. Qed.

(** Job k acts with e: its block, from the state before e, followed by
    the chain of the remaining recorded jobs. *)
Lemma act_block : forall spec cfg e cfg2 es cfg' B k S',
  config_step spec cfg e cfg2 -> actor e = Some (j_jid k) -> In k (all_jobs cfg) ->
  ids_fresh cfg -> c_tasks cfg = T -> contiguous_f (e :: es) ->
  trace spec cfg2 es cfg' -> terminal cfg' -> In (j_jid k) S' ->
  (forall a, In a S' -> a <> j_jid k -> ~ acts a es) ->
  (forall k0, In k0 (all_jobs cfg2) -> In (j_jid k0) S' -> first_act es = Some (j_jid k0) ->
     exists Kk K, runs_sp T [k0] (c_gstate cfg2) (next_state B cfg') Kk /\ chain_sp cfg' B K /\
       map cview (Kk ++ K) = map cview (fork_pairs es)) ->
  ((forall a, first_act es = Some a -> ~ In a S') ->
     c_gstate cfg2 = next_state B cfg' /\
     exists K, chain_sp cfg' B K /\ map cview K = map cview (fork_pairs es)) ->
  exists Kk K, runs_sp T [k] (c_gstate cfg) (next_state B cfg') Kk /\ chain_sp cfg' B K /\
    map cview (Kk ++ K) = map cview (fork_pairs (e :: es)).
Proof.
  intros spec cfg e cfg2 es cfg' B k S' Hstep Ha Hk Hfresh HT Hcont Htr Hterm HkS Hold IH1 IH2.
  (* when k does not act again, nothing old acts first *)
  assert (Hdone : ~ acts (j_jid k) es -> forall a, first_act es = Some a -> ~ In a S').
  { intros Hno a Hf HaS. apply first_act_acts in Hf.
    destruct (Nat.eq_dec a (j_jid k)) as [-> | Hne]; [exact (Hno Hf) | exact (Hold a HaS Hne Hf)]. }
  destruct e as [a | a | a | a b | a | a ch]; simpl in Ha; try discriminate; injection Ha as Ha; subst a.
  - (* a local step *)
    pose proof (step_shape _ _ _ _ Hstep) as [_ [k0 [k' [rest [P1 [P2 [E1 [E2 [Ef [_ [Hst [Eg En]]]]]]]]]]]].
    assert (k0 = k).
    { apply (nodup_jid_eq (all_jobs cfg)); [exact (proj1 Hfresh) | | exact Hk | exact E1].
      apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity. }
    subst k0.
    assert (Hk2 : In k' (all_jobs cfg2))
      by (apply (Permutation_in _ (Permutation_sym P2)); left; reflexivity).
    destruct (has_act (j_jid k) es) eqn:Hact.
    + apply has_act_iff in Hact.
      pose proof (contiguous_f_next _ _ _ Hcont eq_refl Hact) as Hf. rewrite <- E2 in Hf.
      assert (Hk'S : In (j_jid k') S') by (rewrite E2; exact HkS).
      destruct (IH1 k' Hk2 Hk'S Hf) as [Kk [K [R [C E]]]]. rewrite Eg in R.
      exists Kk, K. split; [| split; [exact C | exact E]].
      exact (sp_after_step _ _ _ _ _ Ef E2 Hst R).
    + assert (Hno : ~ acts (j_jid k) es) by (intros H; apply has_act_iff in H; rewrite H in Hact; discriminate).
      assert (Hno' : ~ acts (j_jid k') es) by (rewrite E2; exact Hno).
      pose proof (no_act_skip _ _ _ _ Htr Hterm k' Hk2 Hno') as Hsk.
      destruct (IH2 (Hdone Hno)) as [Hg [K [C E]]].
      exists [], K. split; [| split; [exact C | exact E]].
      rewrite <- Hg, Eg. exact (sp_last_step _ _ _ Ef Hst Hsk).
  - (* a fork *)
    destruct (step_fork _ _ _ _ _ Hstep)
      as [k0 [rest [tid [args [body [t [P1 [P2 [E1 [Hh [Ht [Ec [Eg [_ En]]]]]]]]]]]]]].
    assert (k0 = k).
    { apply (nodup_jid_eq (all_jobs cfg)); [exact (proj1 Hfresh) | | exact Hk | exact E1].
      apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity. }
    subst k0. rewrite HT in Ht.
    assert (Hk2 : In (after_fork k body) (all_jobs cfg2))
      by (apply (Permutation_in _ (Permutation_sym P2)); left; reflexivity).
    assert (Hcv : cview (j_jid k, ch) = cview (j_jid k, mk_child 0%nat t args
                    (merge (j_frame k) (j_lstate k) (c_gstate cfg)))) by (rewrite Ec; reflexivity).
    destruct (has_act (j_jid k) es) eqn:Hact.
    + apply has_act_iff in Hact.
      pose proof (contiguous_f_next _ _ _ Hcont eq_refl Hact) as Hf.
      destruct (IH1 (after_fork k body) Hk2 HkS Hf) as [Kk [K [R [C E]]]]. rewrite Eg in R.
      eexists _, K. split; [exact (sp_after_fork _ _ _ _ _ _ _ _ Hh Ht R) | split; [exact C |]].
      simpl. rewrite <- Hcv, E. reflexivity.
    + assert (Hno : ~ acts (j_jid k) es) by (intros H; apply has_act_iff in H; rewrite H in Hact; discriminate).
      pose proof (no_act_skip _ _ _ _ Htr Hterm (after_fork k body) Hk2 Hno) as Hsk. simpl in Hsk. subst body.
      destruct (IH2 (Hdone Hno)) as [Hg [K [C E]]].
      eexists _, K. split; [rewrite <- Hg, Eg; exact (sp_last_fork _ _ _ _ _ Hh Ht) | split; [exact C |]].
      simpl. rewrite <- Hcv, E. reflexivity.
Qed.

Lemma blk_f_chain : forall spec S cfg es cfg' B, blk_f spec S cfg es cfg' B ->
  terminal cfg' -> contiguous_f es -> ids_fresh cfg -> only_current_f S es -> c_tasks cfg = T ->
  (forall k, In k (all_jobs cfg) -> In (j_jid k) S -> first_act es = Some (j_jid k) ->
     exists Kk K, runs_sp T [k] (c_gstate cfg) (next_state B cfg') Kk /\ chain_sp cfg' B K /\
       map cview (Kk ++ K) = map cview (fork_pairs es)) /\
  ((forall a, first_act es = Some a -> ~ In a S) ->
     c_gstate cfg = next_state B cfg' /\
     exists K, chain_sp cfg' B K /\ map cview K = map cview (fork_pairs es)).
Proof.
  intros spec S cfg es cfg' B H.
  induction H as [S cfg | S cfg j e cfg2 es cfg' B Hstep Ha Hj HjS H IH
                 | S cfg e cfg2 es cfg' B Hstep He H IH];
    intros Hterm Hcont Hfresh Hcur HT.
  - split; [intros k _ _ Hf; discriminate Hf |].
    intros _. split; [reflexivity | exists []; split; [constructor | reflexivity]].
  - (* j acts first *)
    pose proof (blk_f_trace _ _ _ _ _ _ H) as Htr.
    pose proof (step_fresh _ _ _ _ Hstep Hfresh) as Hfresh2.
    pose proof (step_shape _ _ _ _ Hstep) as [HT2 _].
    assert (Hcur2 : only_current_f (j_jid j :: S) es).
    { intros a [<- | Ha'] Hacts; [exact (contiguous_f_next _ _ _ Hcont Ha Hacts) |].
      exfalso. pose proof (Hcur a Ha' (acts_cons _ _ _ Hacts)) as Hf. simpl in Hf. rewrite Ha in Hf.
      injection Hf as Hf. subst a. exact (HjS Ha'). }
    destruct (IH Hterm (contiguous_f_tail _ _ Hcont) Hfresh2 Hcur2 (eq_trans HT2 HT)) as [IH1 IH2].
    assert (Hj1 : In j (all_jobs cfg)) by (unfold all_jobs; apply in_or_app; left; exact Hj).
    destruct (act_block spec cfg e cfg2 es cfg' B j (j_jid j :: S) Hstep Ha Hj1 Hfresh HT Hcont Htr Hterm
                (or_introl eq_refl)) as [Kj [K [R [C E]]]].
    { intros a [<- | Ha'] Hne Hacts; [exact (Hne eq_refl) |].
      pose proof (Hcur a Ha' (acts_cons _ _ _ Hacts)) as Hf. simpl in Hf. rewrite Ha in Hf.
      injection Hf as Hf. subst a. exact (HjS Ha'). }
    { exact IH1. }
    { exact IH2. }
    split.
    + intros k _ HkS Hf. exfalso. simpl in Hf. rewrite Ha in Hf. injection Hf as Hf.
      apply HjS. rewrite Hf. exact HkS.
    + intros _. split; [reflexivity |]. exists (Kj ++ K). split; [constructor; assumption | exact E].
  - (* e is not a first action *)
    pose proof (blk_f_trace _ _ _ _ _ _ H) as Htr.
    pose proof (step_fresh _ _ _ _ Hstep Hfresh) as Hfresh2.
    pose proof (step_shape _ _ _ _ Hstep) as [HT2 Hs].
    assert (Hcur2 : only_current_f S es).
    { intros a Ha' Hacts. pose proof (Hcur a Ha' (acts_cons _ _ _ Hacts)) as Hf. simpl in Hf.
      destruct (actor e) as [b |] eqn:Eb; [| exact Hf].
      injection Hf as <-. exact (contiguous_f_next _ _ _ Hcont Eb Hacts). }
    destruct (IH Hterm (contiguous_f_tail _ _ Hcont) Hfresh2 Hcur2 (eq_trans HT2 HT)) as [IH1 IH2].
    split.
    + intros k Hk HkS Hf. simpl in Hf. destruct (actor e) as [b |] eqn:Eb.
      * (* the job in mid-block acts *)
        injection Hf as Hf. subst b.
        apply (act_block spec cfg e cfg2 es cfg' B k S Hstep Eb Hk Hfresh HT Hcont Htr Hterm HkS);
          [| exact IH1 | exact IH2].
        intros a Ha' Hne Hacts. pose proof (Hcur a Ha' (acts_cons _ _ _ Hacts)) as Hf'.
        simpl in Hf'. rewrite Eb in Hf'. injection Hf' as Hf'. exact (Hne (eq_sym Hf')).
      * (* not an action: k is still there, and nothing changes *)
        destruct (nonact_state spec cfg e cfg2 es Hstep Eb) as [Eg Efp].
        assert (Hk2 : In k (all_jobs cfg2)).
        { apply (step_keeps_exact _ _ _ _ Hstep k Hk); [rewrite Eb; discriminate |].
          intros a Ea Eka. subst e. destruct Hfresh as [Hnd Hlt].
          destruct Hs as [k0 [rest [P1 [E [E1 [_ [_ En]]]]]]].
          apply first_act_acts in Hf.
          destruct (act_ids _ _ _ _ Htr _ Hf) as [Hi | Hi].
          - unfold jids in Hi. rewrite E in Hi.
            assert (k = k0).
            { apply (nodup_jid_eq (all_jobs cfg)); [exact Hnd | exact Hk | | congruence].
              apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity. }
            subst k0. apply (Permutation_NoDup (perm_jids _ _ P1)) in Hnd.
            apply NoDup_cons_iff in Hnd as [Hnin _]. exact (Hnin Hi).
          - rewrite En in Hi. assert (j_jid k < c_next cfg)%nat by (apply Hlt; exact Hk). lia. }
        destruct (IH1 k Hk2 HkS Hf) as [Kk [K [R [C E]]]].
        exists Kk, K. rewrite Efp, <- Eg. split; [exact R | split; [exact C | exact E]].
    + intros Hn. destruct (actor e) as [b |] eqn:Eb.
      * exfalso. apply (Hn b); [simpl; rewrite Eb; reflexivity | exact (He b eq_refl)].
      * destruct (nonact_state spec cfg e cfg2 es Hstep Eb) as [Eg Efp].
        destruct IH2 as [Hg [K [C E]]].
        { intros a Hf. apply Hn. simpl. rewrite Eb. exact Hf. }
        split; [rewrite <- Eg; exact Hg |]. exists K. rewrite Efp. split; [exact C | exact E].
Qed.

End ChainF.

(* ================================================================= *)
(** * 5. Part 2: the Recorded Jobs, in First-Action Order *)
(* ================================================================= *)

(** A block run is a run of the code without newJob. *)
Lemma run_body_seq : forall T c s s' K, run_body T c s s' K -> ⟨ strip c , s ⟩ ↝* ⟨ SKIP , s' ⟩.
Proof.
  intros T c s s' K H. induction H as [c s s' R | c s b' s1 tid args rest t s2 K R Hh Ht H IH].
  - change SKIP with (strip SKIP). apply strip_multi. exact R.
  - eapply multi_step_trans; [apply strip_multi; exact R |].
    rewrite <- (head_newjob_strip _ _ _ _ Hh). exact IH.
Qed.

Lemma runs_sp_seq : forall T l g g' K, runs_sp T l g g' K -> runs_seq l g g'.
Proof.
  intros T l g g' K H. induction H as [g | j js g0 s' K g2 K' Rb Rs IH]; [constructor |].
  econstructor; [exact (run_body_seq _ _ _ _ _ Rb) | exact IH].
Qed.

Lemma chain_sp_chain : forall T cfg' B K, chain_sp T cfg' B K -> chain cfg' B.
Proof.
  intros T cfg' B K H. induction H as [| p c B Kb K R H IH]; constructor; [| exact IH].
  exact (runs_sp_seq _ _ _ _ _ R).
Qed.

(** Running the recorded jobs one at a time, in the order of their first
    actions, gives the trace's final state and records its forks, in
    order. *)
Theorem first_action_run : forall spec T cfg es cfg' B,
  complete_trace spec cfg es cfg' -> contiguous_f es -> ids_fresh cfg -> c_tasks cfg = T ->
  blk_f spec [] cfg es cfg' B ->
  c_gstate cfg = next_state B cfg' /\
  exists K, chain_sp T cfg' B K /\ map cview K = map cview (fork_pairs es).
Proof.
  intros spec T cfg es cfg' B [_ Hterm] Hc Hf HT HB.
  destruct (blk_f_chain T spec [] cfg es cfg' B HB Hterm Hc Hf (fun a H => False_ind _ H) HT) as [_ H2].
  apply H2. intros a _ H. exact H.
Qed.

(** And the facts that the sorting proof needs hold along that order. *)
Theorem first_action_facts : forall spec before T cfg es cfg' B,
  (forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' -> before a b -> before a' b') ->
  (forall a a' b b', same a a' -> same b b' -> sp_dep spec a b = sp_dep spec a' b') ->
  complete_trace spec cfg es cfg' -> contiguous_f es -> ids_fresh cfg -> c_tasks cfg = T ->
  over_ok spec cfg -> blk_f spec [] cfg es cfg' B -> waits_complete spec before B ->
  (forall p t φ, In p (map fst B) -> sp_cond spec (j_tid p) t = Some φ -> head_newjob (j_body p) = None) ->
  facts before (indep_s spec) (cond_s spec) (map fst B) (next_state B cfg').
Proof.
  intros spec before T cfg es cfg' B Hbj Hds Hct Hc Hf HT Hok HB Hwc Hnf.
  destruct (first_action_run spec T cfg es cfg' B Hct Hc Hf HT HB) as [_ [K [C _]]].
  eapply facts_from_chain; [exact (chain_sp_chain _ _ _ _ C) |].
  intros pre p c post E.
  exact (facts_snapshot_f spec before Hbj Hds B Hwc [] cfg es cfg' HB Hf Hok Hnf pre p c post E).
Qed.

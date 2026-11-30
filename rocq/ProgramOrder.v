(** ProgramOrder.v — Serializable Executions End as in Program Order

    Connects the scheduler's traces (Jobs.v) to [sort_correct]
    (Canonical.v).  [blk] records, for each job, the configuration at its
    first local step, in the order the jobs start.  In a serializable
    trace each job then runs its whole body as one block, so running the
    jobs one at a time in this order reproduces the trace ([blk_chain]).
    At each first step, SC_Local's re-check and the completeness of the
    wait sets give the facts [sort_correct] needs. *)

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

Open Scope list_scope.

(* ================================================================= *)
(** * 1. First Steps *)
(* ================================================================= *)

Section Blocks.
Variable spec : sched_spec.

(** [blk S cfg es cfg' B]: from cfg, the events es lead to cfg', and B
    lists each job that takes its first local step in es (its id not in
    S), with the configuration just before that step. *)
Inductive blk : list job_id -> config -> list event -> config -> list (job * config) -> Prop :=
  | blk_nil : forall S cfg, blk S cfg [] cfg []
  | blk_new : forall S cfg j cfg2 es cfg' B,
      config_step spec cfg (ELocal (j_jid j)) cfg2 -> In j (c_running cfg) ->
      ~ In (j_jid j) S -> blk (j_jid j :: S) cfg2 es cfg' B ->
      blk S cfg (ELocal (j_jid j) :: es) cfg' ((j, cfg) :: B)
  | blk_old : forall S cfg e cfg2 es cfg' B,
      config_step spec cfg e cfg2 -> (forall a, e = ELocal a -> In a S) ->
      blk S cfg2 es cfg' B -> blk S cfg (e :: es) cfg' B.

Lemma blk_trace : forall S cfg es cfg' B, blk S cfg es cfg' B -> trace spec cfg es cfg'.
Proof.
  intros S cfg es cfg' B H. induction H; econstructor; eassumption.
Qed.

Lemma blk_exists : forall cfg es cfg', trace spec cfg es cfg' ->
  forall S, exists B, blk S cfg es cfg' B.
Proof.
  intros cfg es cfg' H. induction H as [cfg | cfg1 e cfg2 es cfg3 Hstep Htr IH]; intros S.
  - exists []. constructor.
  - destruct e as [a | a | a | a b | a | a c];
      try (destruct (IH S) as [B HB]; exists B;
           apply (blk_old S cfg1 _ cfg2); [exact Hstep | intros ? Hc; discriminate Hc | exact HB]).
    destruct (in_dec Nat.eq_dec a S) as [Hin | Hnin].
    + destruct (IH S) as [B HB]. exists B. apply (blk_old S cfg1 _ cfg2); [exact Hstep | | exact HB].
      intros a' Ha. injection Ha as <-. exact Hin.
    + pose proof (step_shape _ _ _ _ Hstep) as [_ [j [j' [rest [_ [_ [Ej [_ [_ [Hj _]]]]]]]]]].
      subst a. destruct (IH (j_jid j :: S)) as [B HB].
      exists ((j, cfg1) :: B). apply (blk_new S cfg1 j cfg2); assumption.
Qed.

(** The shared state when the next job starts (or at the end). *)
Definition next_state (B : list (job * config)) (cfg' : config) : state :=
  match B with [] => c_gstate cfg' | (_, c) :: _ => c_gstate c end.

(** Each recorded job, run alone from the state at its first step, ends in
    the state at the next job's first step. *)
Inductive chain (cfg' : config) : list (job * config) -> Prop :=
  | chain_nil : chain cfg' []
  | chain_cons : forall p c B,
      runs_seq [p] (c_gstate c) (next_state B cfg') -> chain cfg' B ->
      chain cfg' ((p, c) :: B).

Lemma chain_runs : forall cfg' B, chain cfg' B ->
  runs_seq (map fst B) (next_state B cfg') (c_gstate cfg').
Proof.
  intros cfg' B H. induction H as [| p c B R H IH]; simpl; [constructor |].
  apply runs_seq_cons. exists (next_state B cfg'). split; assumption.
Qed.

(** One step of job k, followed by the rest of its body: a run of k. *)
Lemma run_after_step : forall k k' g s',
  j_frame k' = j_frame k ->
  ⟨ j_body k , merge (j_frame k) (j_lstate k) g ⟩ ↝ ⟨ j_body k' , j_lstate k' ⟩ ->
  runs_seq [k'] (merge (j_frame k) g (j_lstate k')) s' -> runs_seq [k] g s'.
Proof.
  intros k k' g s' Hf Hst R.
  inversion R as [| ? ? ? s'' ? Rk Rn]; subst. inversion Rn; subst.
  rewrite Hf, merge_self in Rk. rewrite Hf, merge_shadow.
  econstructor; [| constructor].
  eapply MS_Step; [apply strip_step; exact Hst | exact Rk].
Qed.

(** A last step: the job has nothing left to do. *)
Lemma run_last_step : forall k k' g,
  j_frame k' = j_frame k ->
  ⟨ j_body k , merge (j_frame k) (j_lstate k) g ⟩ ↝ ⟨ j_body k' , j_lstate k' ⟩ ->
  strip (j_body k') = SKIP -> runs_seq [k] g (merge (j_frame k) g (j_lstate k')).
Proof.
  intros k k' g Hf Hst Hsk. econstructor; [| constructor].
  eapply MS_Step; [apply strip_step; exact Hst |]. rewrite Hsk. apply MS_Refl.
Qed.

(** Old jobs (in S) that step again in es are the job in mid-block. *)
Definition only_current (S : list job_id) (es : list event) : Prop :=
  forall a, In a S -> In (ELocal a) es -> first_local es = Some a.

Lemma blk_chain : forall S cfg es cfg' B, blk S cfg es cfg' B ->
  terminal cfg' -> contiguous es -> ids_fresh cfg -> only_current S es ->
  (forall k, In k (all_jobs cfg) -> In (j_jid k) S -> first_local es = Some (j_jid k) ->
     runs_seq [k] (c_gstate cfg) (next_state B cfg')) /\
  ((forall a, first_local es = Some a -> ~ In a S) -> c_gstate cfg = next_state B cfg') /\
  chain cfg' B.
Proof.
  intros S cfg es cfg' B H.
  induction H as [S cfg | S cfg j cfg2 es cfg' B Hstep Hj HjS H IH
                 | S cfg e cfg2 es cfg' B Hstep He H IH];
    intros Hterm Hcont Hfresh Hcur.
  - split; [intros k _ _ Hf; discriminate Hf | split; [reflexivity | constructor]].
  - pose proof (blk_trace _ _ _ _ _ H) as Htr.
    pose proof (step_fresh _ _ _ _ Hstep Hfresh) as Hfresh2.
    pose proof (step_shape _ _ _ _ Hstep) as [_ [k [k' [rest [P1 [P2 [E1 [E2 [Ef [Hk [Hst [Eg En]]]]]]]]]]]].
    assert (Hjk : j = k).
    { apply (nodup_jid_eq (all_jobs cfg)); [exact (proj1 Hfresh) | | | congruence].
      - unfold all_jobs. apply in_or_app. left. exact Hj.
      - apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity. }
    subst k.
    assert (Hk2 : In k' (all_jobs cfg2))
      by (apply (Permutation_in _ (Permutation_sym P2)); left; reflexivity).
    (* no old job steps again *)
    assert (Hold : forall a, In a S -> ~ In (ELocal a) es).
    { intros a Ha Hin. pose proof (Hcur a Ha (or_intror Hin)) as Hf. simpl in Hf.
      injection Hf as Hf. subst a. exact (HjS Ha). }
    assert (Hcur2 : only_current (j_jid j :: S) es).
    { intros a [<- | Ha] Hin; [exact (contiguous_next _ _ Hcont Hin) | exfalso; exact (Hold a Ha Hin)]. }
    destruct (IH Hterm (contiguous_tail _ _ Hcont) Hfresh2 Hcur2) as [IH1 [IH2 IH3]].
    split; [| split].
    + intros k0 _ Hk0 Hf. simpl in Hf. injection Hf as Hf. exfalso. apply HjS. rewrite Hf. exact Hk0.
    + intros _. reflexivity.
    + constructor; [| exact IH3].
      destruct (has_local (j_jid j) es) eqn:Hl.
      * apply has_local_iff in Hl. pose proof (contiguous_next _ _ Hcont Hl) as Hf.
        rewrite <- E2 in Hf. specialize (IH1 k' Hk2 (or_introl (eq_sym E2)) Hf).
        rewrite Eg in IH1. exact (run_after_step _ _ _ _ Ef Hst IH1).
      * assert (Hno : ~ In (ELocal (j_jid k')) es).
        { rewrite E2. intros Hin. apply has_local_iff in Hin. rewrite Hin in Hl. discriminate. }
        pose proof (no_local_skip _ _ _ _ Htr Hterm k' Hk2 Hno) as Hsk.
        assert (Hg : c_gstate cfg2 = next_state B cfg').
        { apply IH2. intros a Hf [<- | Ha].
          - apply first_local_In in Hf. rewrite E2 in Hno. exact (Hno Hf).
          - apply first_local_In in Hf. exact (Hold a Ha Hf). }
        rewrite <- Hg, Eg. exact (run_last_step _ _ _ Ef Hst Hsk).
  - pose proof (blk_trace _ _ _ _ _ H) as Htr.
    pose proof (step_fresh _ _ _ _ Hstep Hfresh) as Hfresh2.
    destruct Hfresh as [Hnd Hlt].
    pose proof (step_shape _ _ _ _ Hstep) as [_ Hs].
    assert (Hcur2 : only_current S es).
    { intros a Ha Hin. pose proof (Hcur a Ha (or_intror Hin)) as Hf.
      destruct e as [b | b | b | b c | b | b c]; simpl in Hf; try exact Hf.
      injection Hf as <-. exact (contiguous_next _ _ Hcont Hin). }
    destruct (IH Hterm (contiguous_tail _ _ Hcont) Hfresh2 Hcur2) as [IH1 [IH2 IH3]].
    split; [| split; [| exact IH3]].
    + intros k0 Hk0 HkS Hf.
      destruct e as [a | a | a | a b | a | a c]; simpl in Hf.
      * (* the job in mid-block steps *)
        injection Hf as Hf.
        destruct Hs as [k [k' [rest [P1 [P2 [E1 [E2 [Ef [Hk [Hst [Eg En]]]]]]]]]]].
        assert (k0 = k).
        { apply (nodup_jid_eq (all_jobs cfg)); [exact Hnd | exact Hk0 | | congruence].
          apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity. }
        subst k0.
        assert (Hk2 : In k' (all_jobs cfg2))
          by (apply (Permutation_in _ (Permutation_sym P2)); left; reflexivity).
        destruct (has_local a es) eqn:Hl.
        -- apply has_local_iff in Hl. pose proof (contiguous_next _ _ Hcont Hl) as Hf2.
           rewrite <- E2 in Hf2.
           assert (HkS' : In (j_jid k') S) by (replace (j_jid k') with (j_jid k) by congruence; exact HkS).
           specialize (IH1 k' Hk2 HkS' Hf2). rewrite Eg in IH1.
           exact (run_after_step _ _ _ _ Ef Hst IH1).
        -- assert (Hno : ~ In (ELocal (j_jid k')) es).
           { rewrite E2. intros Hin. apply has_local_iff in Hin. rewrite Hin in Hl. discriminate. }
           pose proof (no_local_skip _ _ _ _ Htr Hterm k' Hk2 Hno) as Hsk.
           assert (Hg : c_gstate cfg2 = next_state B cfg').
           { apply IH2. intros b Hfb HbS. apply first_local_In in Hfb.
             pose proof (Hcur b HbS (or_intror Hfb)) as Hfc. simpl in Hfc.
             injection Hfc as <-. rewrite E2 in Hno. exact (Hno Hfb). }
           rewrite <- Hg, Eg. exact (run_last_step _ _ _ Ef Hst Hsk).
      * (* a job terminates: not k0, which steps later *)
        destruct Hs as [k [rest [P1 [E [E1 [Hb [Eg En]]]]]]].
        apply (Permutation_in _ P1) in Hk0 as [<- | Hk0].
        -- exfalso. apply first_local_In in Hf.
           destruct (local_ids _ _ _ _ Htr _ Hf) as [Hi | Hi].
           ++ unfold jids in Hi. rewrite E in Hi.
              apply (Permutation_NoDup (perm_jids _ _ P1)) in Hnd.
              apply NoDup_cons_iff in Hnd as [Hnin _]. exact (Hnin Hi).
           ++ rewrite En in Hi.
              assert (j_jid k < c_next cfg)%nat by
                (apply Hlt; apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity).
              lia.
        -- rewrite <- Eg. apply IH1; [rewrite E; exact Hk0 | exact HkS | exact Hf].
      * destruct Hs as [P [Eg _]]. rewrite <- Eg. apply IH1; [apply (Permutation_in _ P); exact Hk0 | exact HkS | exact Hf].
      * destruct Hs as [P [Eg _]]. rewrite <- Eg. apply IH1; [apply (Permutation_in _ P); exact Hk0 | exact HkS | exact Hf].
      * destruct Hs as [P [Eg _]]. rewrite <- Eg. apply IH1; [apply (Permutation_in _ P); exact Hk0 | exact HkS | exact Hf].
      * (* a fork: the parent continues with the same view *)
        destruct Hs as [k [k' [rest [P1 [P2 [E1 [E2 [Hv [Ec [Eg En]]]]]]]]]].
        apply (Permutation_in _ P1) in Hk0 as [<- | Hk0].
        -- assert (Hk2 : In k' (all_jobs cfg2))
             by (apply (Permutation_in _ (Permutation_sym P2)); left; reflexivity).
           rewrite E1, <- E2 in HkS, Hf.
           specialize (IH1 k' Hk2 HkS Hf). rewrite Eg in IH1.
           exact (runs_seq_head_view k k' [] _ _ (eq_sym Hv) IH1).
        -- rewrite <- Eg. apply IH1; [| exact HkS | exact Hf].
           apply (Permutation_in _ (Permutation_sym P2)). right. right. exact Hk0.
    + intros Hn. destruct e as [a | a | a | a b | a | a c].
      * exfalso. apply (Hn a); [reflexivity | apply He; reflexivity].
      * destruct Hs as [k [rest [_ [_ [_ [_ [Eg _]]]]]]]. rewrite <- Eg. apply IH2. exact Hn.
      * destruct Hs as [_ [Eg _]]. rewrite <- Eg. apply IH2. exact Hn.
      * destruct Hs as [_ [Eg _]]. rewrite <- Eg. apply IH2. exact Hn.
      * destruct Hs as [_ [Eg _]]. rewrite <- Eg. apply IH2. exact Hn.
      * destruct Hs as [k [k' [rest [_ [_ [_ [_ [_ [_ [Eg _]]]]]]]]]]. rewrite <- Eg. apply IH2. exact Hn.
Qed.

(* ================================================================= *)
(** * 2. Jobs Keep Their View Until They Step *)
(* ================================================================= *)

(** What the conditions and the runs see of a job. *)
Definition same (a b : job) : Prop :=
  j_jid a = j_jid b /\ j_tid a = j_tid b /\ j_lstate a = j_lstate b /\
  j_frame a = j_frame b /\ strip (j_body a) = strip (j_body b).

Lemma same_refl : forall a, same a a.
Proof. intros a. repeat split; reflexivity. Qed.

Lemma same_sym : forall a b, same a b -> same b a.
Proof. intros a b [E1 [E2 [E3 [E4 E5]]]]. repeat split; congruence. Qed.

Lemma same_trans : forall a b c, same a b -> same b c -> same a c.
Proof. intros a b c [A1 [A2 [A3 [A4 A5]]]] [B1 [B2 [B3 [B4 B5]]]]. repeat split; congruence. Qed.

Ltac in_app :=
  repeat match goal with
  | H : In _ (_ ++ _) |- _ => apply in_app_or in H; destruct H as [H | H]
  | H : In _ (_ :: _) |- _ => destruct H as [H | H]
  | H : In _ (map fst (_ ++ _)) |- _ => rewrite map_app in H
  | H : In _ (map fst (_ :: _)) |- _ => simpl in H
  end.

(** A step keeps every job that neither steps nor terminates, up to
    [same]. *)
Lemma step_keeps : forall cfg e cfg2, config_step spec cfg e cfg2 ->
  forall k, In k (all_jobs cfg) ->
  (forall a, e = ELocal a -> j_jid k <> a) -> (forall a, e = ETerm a -> j_jid k <> a) ->
  exists k2, In k2 (all_jobs cfg2) /\ same k k2.
Proof.
  intros cfg e cfg2 H k Hk HL HT. unfold all_jobs in *.
  destruct H; simpl in *; repeat rewrite map_app in *; simpl in *.
  - assert (k <> j) by (intros ->; exact (HL _ eq_refl eq_refl)).
    exists k. split; [| apply same_refl].
    in_app; try (subst; contradiction); auto 20 using in_or_app, in_eq, in_cons.
  - assert (k <> j) by (intros ->; exact (HT _ eq_refl eq_refl)).
    exists k. split; [| apply same_refl].
    in_app; try (subst; contradiction); auto 20 using in_or_app, in_eq, in_cons.
  - exists k. split; [| apply same_refl].
    in_app; subst; auto 20 using in_or_app, in_eq, in_cons.
  - exists k. split; [| apply same_refl].
    in_app; subst; auto 20 using in_or_app, in_eq, in_cons.
  - exists k. split; [| apply same_refl].
    in_app; subst; auto 20 using in_or_app, in_eq, in_cons.
  - in_app.
    + exists k. split; [| apply same_refl]. auto 20 using in_or_app, in_eq, in_cons.
    + subst k. eexists. split.
      * apply in_or_app. left. apply in_or_app. right. left. reflexivity.
      * repeat split; simpl; try reflexivity. symmetry. eapply head_newjob_strip. eassumption.
    + exists k. split; [| apply same_refl]. auto 20 using in_or_app, in_eq, in_cons.
    + exists k. split; [| apply same_refl]. auto 20 using in_or_app, in_eq, in_cons.
Qed.

Lemma blk_ids : forall S cfg es cfg' B, blk S cfg es cfg' B ->
  forall y c, In (y, c) B -> ~ In (j_jid y) S /\ In (ELocal (j_jid y)) es.
Proof.
  intros S cfg es cfg' B H. induction H as [| S cfg j cfg2 es cfg' B Hstep Hj HjS H IH
                                            | S cfg e cfg2 es cfg' B Hstep He H IH];
    intros y c Hin; [contradiction | |].
  - destruct Hin as [Hin | Hin].
    + injection Hin as <- <-. split; [exact HjS | left; reflexivity].
    + destruct (IH y c Hin) as [H1 H2]. split; [intros Hy; apply H1; right; exact Hy | right; exact H2].
  - destruct (IH y c Hin) as [H1 H2]. split; [exact H1 | right; exact H2].
Qed.

Lemma blk_nodup : forall S cfg es cfg' B, blk S cfg es cfg' B ->
  NoDup (map (fun x => j_jid (fst x)) B).
Proof.
  intros S cfg es cfg' B H.
  induction H as [S cfg | S cfg j cfg2 es cfg' B Hstep Hj HjS H IH | S cfg e cfg2 es cfg' B Hstep He H IH];
    [constructor | | exact IH].
  simpl. constructor; [| exact IH]. intros Hin. apply in_map_iff in Hin as [[y c] [Ey Hy]]. simpl in Ey.
  destruct (blk_ids _ _ _ _ _ H y c Hy) as [Hn _]. apply Hn. left. exact (eq_sym Ey).
Qed.

(** A job that takes its first step later is, in every earlier
    configuration, the same as at its first step. *)
Lemma blk_views : forall S cfg es cfg' B, blk S cfg es cfg' B -> ids_fresh cfg ->
  forall y c, In (y, c) B -> forall y0, In y0 (all_jobs cfg) -> j_jid y0 = j_jid y -> same y0 y.
Proof.
  intros S cfg es cfg' B H. induction H as [| S cfg j cfg2 es cfg' B Hstep Hj HjS H IH
                                            | S cfg e cfg2 es cfg' B Hstep He H IH];
    intros Hfresh y c Hin y0 Hy0 Ey; [contradiction | |].
  - destruct Hin as [Hin | Hin].
    + injection Hin as <- <-.
      assert (y0 = j).
      { apply (nodup_jid_eq (all_jobs cfg)); [exact (proj1 Hfresh) | exact Hy0 | | exact Ey].
        unfold all_jobs. apply in_or_app. left. exact Hj. }
      subst. apply same_refl.
    + destruct (blk_ids _ _ _ _ _ H y c Hin) as [Hn _].
      destruct (step_keeps _ _ _ Hstep y0 Hy0) as [y2 [Hy2 Hs]].
      * intros a Ea. injection Ea as <-. intros E. apply Hn. left. congruence.
      * intros a Ea. discriminate Ea.
      * apply (same_trans _ y2); [exact Hs |].
        apply (IH (step_fresh _ _ _ _ Hstep Hfresh) y c Hin y2 Hy2).
        destruct Hs as [E _]. congruence.
  - destruct (blk_ids _ _ _ _ _ H y c Hin) as [Hn Hl].
    destruct Hfresh as [Hnd Hlt].
    destruct (step_keeps _ _ _ Hstep y0 Hy0) as [y2 [Hy2 Hs]].
    + intros a Ea Eb. subst e. apply (blk_ids _ _ _ _ _ (blk_old _ _ _ _ _ _ _ Hstep He H) y c) in Hin.
      apply (proj1 Hin). rewrite <- Ey, Eb. exact (He a eq_refl).
    + intros a Ea Eb. subst e.
      pose proof (step_shape _ _ _ _ Hstep) as [_ [k [rest [P1 [E [E1 [_ [_ En]]]]]]]].
      destruct (local_ids _ _ _ _ (blk_trace _ _ _ _ _ H) _ Hl) as [Hi | Hi].
      * unfold jids in Hi. rewrite E in Hi.
        assert (y0 = k).
        { apply (nodup_jid_eq (all_jobs cfg)); [exact Hnd | exact Hy0 | | congruence].
          apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity. }
        subst y0. apply (Permutation_NoDup (perm_jids _ _ P1)) in Hnd.
        apply NoDup_cons_iff in Hnd as [Hnin _]. apply Hnin. rewrite Ey. exact Hi.
      * rewrite En in Hi. assert (j_jid y0 < c_next cfg)%nat by (apply Hlt; exact Hy0). lia.
    + apply (same_trans _ y2); [exact Hs |].
      apply (IH (step_fresh _ _ _ _ Hstep (conj Hnd Hlt)) y c Hin y2 Hy2).
      destruct Hs as [E _]. congruence.
Qed.

(** SC_Local's re-check, at a job's first step. *)
Lemma local_still_ok : forall cfg j cfg2,
  config_step spec cfg (ELocal (j_jid j)) cfg2 -> In j (c_running cfg) -> ids_fresh cfg ->
  exists jr1 jr2, c_running cfg = jr1 ++ j :: jr2 /\
    still_ok spec (c_gstate cfg) j (jr1 ++ jr2 ++ map fst (c_waiting cfg))
             (c_waiting cfg) (c_over cfg).
Proof.
  intros cfg j cfg2 H Hj Hfresh. inversion H as [jr1 j0 jr2 jw g T n ov body' s' Hok Hst Hq E0 E1 E2 | | | | |].
  subst. simpl in *.
  assert (j0 = j).
  { apply (nodup_jid_eq (all_jobs {| c_running := jr1 ++ j0 :: jr2; c_waiting := jw;
                                     c_gstate := g; c_tasks := T; c_next := n; c_over := ov |}));
      [exact (proj1 Hfresh) | | | exact E1];
      unfold all_jobs; simpl; apply in_or_app; left; [apply in_or_app; right; left; reflexivity | exact Hj]. }
  subst j0. exists jr1, jr2. split; [reflexivity | exact Hok].
Qed.

End Blocks.

(* ================================================================= *)
(** * 3. The Facts at Each First Step *)
(* ================================================================= *)

Section Facts.
Variable spec : sched_spec.

(** Program order, on job ids. *)
Variable before : job -> job -> Prop.
Hypothesis before_jid : forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' ->
  before a b -> before a' b'.

(** The dependence analysis looks at what a job is, not at its record. *)
Hypothesis dep_same : forall a a' b b', same a a' -> same b b' ->
  sp_dep spec a b = sp_dep spec a' b'.

Definition cond_s (b a : job) (s : state) : Prop :=
  exists φ, sp_cond spec (j_tid b) (j_tid a) = Some φ /\
            cond_eval s (j_lstate b) (j_lstate a) φ = true.

Definition indep_s (a b : job) : Prop :=
  sp_dep spec a b = false /\ sp_dep spec b a = false.

(** Completeness of the wait sets (soundness of the dependence analysis
    and of the order dependences): at each job p's first step, for p and
    every job y that has not started, each job a that precedes y in
    program order, has not started, and is related to y, is a job y
    overtook or waits for, or y still waits for a task (whose jobs,
    such as a, may not exist yet). *)
Definition waits_at (p : job) (c : config) (post : list (job * config)) : Prop :=
  forall y, In y (all_jobs c) -> (j_jid y = j_jid p \/ In (j_jid y) (map (fun x => j_jid (fst x)) post)) ->
  forall a, In a (map fst post) -> before a y ->
  (sp_dep spec a y = true \/ sp_dep spec y a = true) ->
  (exists a0, In a0 (all_jobs c) /\ j_jid a0 = j_jid a /\
      (In (j_jid a) (c_over c (j_jid y)) \/
       exists w, In (y, w) (c_waiting c) /\ In (j_jid a) (ws_jobs w)))
  \/ (exists w, In (y, w) (c_waiting c) /\ ws_tasks w <> []).

Definition waits_complete (B : list (job * config)) : Prop :=
  forall pre p c post, B = pre ++ (p, c) :: post -> waits_at p c post.

Lemma cond_same : forall b b' a a' s, same b b' -> same a a' -> cond_s b a s -> cond_s b' a' s.
Proof.
  intros b b' a a' s [_ [Tb [Lb _]]] [_ [Ta [La _]]] [φ [H1 H2]].
  exists φ. rewrite <- Tb, <- Ta, <- Lb, <- La. split; assumption.
Qed.

Lemma blk_suffix : forall S cfg es cfg' B, blk spec S cfg es cfg' B -> ids_fresh cfg ->
  forall pre p c post, B = pre ++ (p, c) :: post ->
  ids_fresh c /\ (exists cfg2, config_step spec c (ELocal (j_jid p)) cfg2) /\
  In p (c_running c) /\ exists S' es', blk spec S' c es' cfg' ((p, c) :: post).
Proof.
  intros S cfg es cfg' B H. induction H as [| S cfg j cfg2 es cfg' B Hstep Hj HjS H IH
                                            | S cfg e cfg2 es cfg' B Hstep He H IH];
    intros Hfresh pre p c post E.
  - destruct pre; discriminate E.
  - destruct pre as [| x pre]; simpl in E.
    + inversion E; subst. split; [exact Hfresh | split; [exists cfg2; exact Hstep | split; [exact Hj |]]].
      exists S, (ELocal (j_jid p) :: es). apply (blk_new spec S c p cfg2); assumption.
    + inversion E; subst. exact (IH (step_fresh _ _ _ _ Hstep Hfresh) pre p c post eq_refl).
  - exact (IH (step_fresh _ _ _ _ Hstep Hfresh) pre p c post E).
Qed.

Lemma nodup_app_disj : forall (A : Type) (l1 l2 : list A) x,
  NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  intros A l1. induction l1 as [| a l1 IH]; intros l2 x Hnd H1 H2; [contradiction |].
  simpl in Hnd. apply NoDup_cons_iff in Hnd as [Ha Hnd].
  destruct H1 as [<- | H1]; [apply Ha; apply in_or_app; right; exact H2 | exact (IH l2 x Hnd H1 H2)].
Qed.

Lemma running_not_waiting : forall c p w, ids_fresh c ->
  In p (c_running c) -> ~ In (p, w) (c_waiting c).
Proof.
  intros c p w [Hnd _] Hr Hw. unfold all_jobs in Hnd. rewrite map_app in Hnd.
  apply (nodup_app_disj _ _ _ (j_jid p) Hnd); [apply in_map; exact Hr |].
  apply in_map. apply (in_map fst) in Hw. exact Hw.
Qed.

(** The facts at a job p's first action, from the re-check at that point
    ([still_ok]), the views of the later jobs, and the completeness of the
    wait sets there. *)
(** [facts_core] in any state where the re-check holds. *)
Lemma facts_core_s : forall s p c post jr1 jr2,
  ids_fresh c -> In p (c_running c) -> c_running c = jr1 ++ p :: jr2 ->
  still_ok spec s p (jr1 ++ jr2 ++ map fst (c_waiting c)) (c_waiting c) (c_over c) ->
  NoDup (map (fun x => j_jid (fst x)) post) ->
  ~ In (j_jid p) (map (fun x => j_jid (fst x)) post) ->
  (forall y c' y0, In (y, c') post -> In y0 (all_jobs c) -> j_jid y0 = j_jid y -> same y0 y) ->
  waits_at p c post ->
  facts_at before indep_s cond_s p (map fst post) s.
Proof.
  intros s p c post jr1 jr2 Hfc Hp Erun [Ok1 OkF] Hnd Hpn Hview0 Hwc0.
  set (others := jr1 ++ jr2 ++ map fst (c_waiting c)) in *.
  assert (Hview : forall y y0, In y (map fst post) -> In y0 (all_jobs c) -> j_jid y0 = j_jid y -> same y0 y).
  { intros y y0 Hy Hy0 Ey. apply in_map_iff in Hy as [[y' c'] [Ey' Hy]]. simpl in Ey'. subst y'.
    exact (Hview0 y c' y0 Hy Hy0 Ey). }
  assert (Hpost : forall y, In y (map fst post) -> In (j_jid y) (map (fun x => j_jid (fst x)) post)).
  { intros y Hy. apply in_map_iff in Hy as [[y' c'] [Ey' Hy]]. simpl in Ey'. subst y'.
    apply in_map_iff. exists (y, c'). split; [reflexivity | exact Hy]. }
  assert (Hnp : forall y, In y (map fst post) -> j_jid y <> j_jid p).
  { intros y Hy Ey. apply Hpn. rewrite <- Ey. exact (Hpost y Hy). }
  assert (Hoth : forall a0, In a0 (all_jobs c) -> j_jid a0 <> j_jid p -> In a0 others).
  { intros a0 Ha0 Hne. unfold all_jobs in Ha0. rewrite Erun in Ha0. unfold others.
    apply in_app_or in Ha0 as [Ha0 | Ha0].
    - apply in_app_or in Ha0 as [Ha0 | [<- | Ha0]];
        [apply in_or_app; left; exact Ha0 | contradiction | apply in_or_app; right; apply in_or_app; left; exact Ha0].
    - apply in_or_app. right. apply in_or_app. right. exact Ha0. }
  assert (Hall : forall a0, In a0 others -> In a0 (all_jobs c)).
  { intros a0 Ha0. unfold others in Ha0. unfold all_jobs. rewrite Erun.
    apply in_app_or in Ha0 as [Ha0 | Ha0]; [apply in_or_app; left; apply in_or_app; left; exact Ha0 |].
    apply in_app_or in Ha0 as [Ha0 | Ha0]; [apply in_or_app; left; apply in_or_app; right; right; exact Ha0 |].
    apply in_or_app. right. exact Ha0. }
  assert (Hcl : forall y0, in_closure (c_over c) (c_waiting c) others p y0 -> In y0 others).
  { intros y0 H. destruct H; assumption. }
  assert (Hpc : In p (all_jobs c)) by (unfold all_jobs; apply in_or_app; left; exact Hp).
  assert (Hdec : forall a b, indep_s a b \/ sp_dep spec a b = true \/ sp_dep spec b a = true).
  { intros a b. unfold indep_s. destruct (sp_dep spec a b), (sp_dep spec b a); auto. }
  destruct OkF as [Fix | [Ok2 Ok3]].
  { (* every condition of p for a job it overtook reads only parameters *)
    left. intros y Hy Hb. destruct (Hdec p y) as [Hi | Hd]; [left; exact Hi | right].
    assert (Hd' : sp_dep spec y p = true \/ sp_dep spec p y = true)
      by (destruct Hd as [Hd | Hd]; [right | left]; exact Hd).
    destruct (Hwc0 p Hpc (or_introl eq_refl) y Hy Hb Hd')
      as [[a0 [Ha0 [Ea Hw]]] | [w [Hw _]]];
      [| exfalso; exact (running_not_waiting c p w Hfc Hp Hw)].
    destruct Hw as [Ho | [w [Hw _]]]; [| exfalso; exact (running_not_waiting c p w Hfc Hp Hw)].
    assert (Ha0o : In a0 others) by (apply Hoth; [exact Ha0 | rewrite Ea; exact (Hnp y Hy)]).
    assert (Ho' : In (j_jid a0) (c_over c (j_jid p))) by (rewrite Ea; exact Ho).
    pose proof (Hview y a0 Hy Ha0 Ea) as Sy.
    destruct (Fix a0 Ha0o Ho') as [ψ [Hψ Hng]].
    destruct Sy as [_ [Et _]].
    split.
    - destruct (Ok1 a0 Ha0o Ho') as [φ [H1 H2]].
      apply (cond_same p p a0 y); [apply same_refl | exact (Hview y a0 Hy Ha0 Ea) | exists φ; split; assumption].
    - intros s1 s2 [φ [H1 H2]]. exists φ. split; [exact H1 |].
      rewrite <- Et in H1. rewrite Hψ in H1. injection H1 as <-.
      rewrite <- H2. apply cond_eval_nogl. exact Hng. }
  right.
  exists (fun y => exists y0, In y0 others /\ j_jid y0 = j_jid y /\ In (j_jid y) (c_over c (j_jid p))).
  exists (fun y => exists y0, j_jid y0 = j_jid y /\ in_closure (c_over c) (c_waiting c) others p y0).
  split; [| split; [| split]].
  - (* overtaken jobs are in the closure *)
    intros y [y0 [Hy0 [Ey Ho]]]. exists y0. split; [exact Ey |]. apply cl_over; [exact Hy0 | rewrite Ey; exact Ho].
  - (* (A1) *)
    intros y Hy Hb. destruct (Hdec p y) as [Hi | Hd]; [left; exact Hi | right].
    assert (Hd' : sp_dep spec y p = true \/ sp_dep spec p y = true)
      by (destruct Hd as [Hd | Hd]; [right | left]; exact Hd).
    destruct (Hwc0 p Hpc (or_introl eq_refl) y Hy Hb Hd')
      as [[a0 [Ha0 [Ea Hw]]] | [w [Hw _]]].
    + destruct Hw as [Ho | [w [Hw _]]]; [| exfalso; exact (running_not_waiting c p w Hfc Hp Hw)].
      assert (Ha0o : In a0 others) by (apply Hoth; [exact Ha0 | rewrite Ea; exact (Hnp y Hy)]).
      split; [exists a0; split; [exact Ha0o | split; [exact Ea | exact Ho]] |].
      assert (Ho' : In (j_jid a0) (c_over c (j_jid p))) by (rewrite Ea; exact Ho).
      destruct (Ok1 a0 Ha0o Ho') as [φ [H1 H2]].
      apply (cond_same p p a0 y); [apply same_refl | exact (Hview y a0 Hy Ha0 Ea) | exists φ; split; assumption].
    + exfalso. exact (running_not_waiting c p w Hfc Hp Hw).
  - (* (A2) *)
    intros y y' Hy Hy' _ _ Hne [y0 [Ey Cy]] [y0' [Ey' Cy']].
    assert (Hy0 : In y0 (all_jobs c)) by (apply Hall; apply Hcl; exact Cy).
    assert (Hy0' : In y0' (all_jobs c)) by (apply Hall; apply Hcl; exact Cy').
    assert (Hne' : j_jid y0 <> j_jid y0').
    { rewrite Ey, Ey'. intros Ej. apply Hne.
      apply in_map_iff in Hy as [[z c1] [Ez Hz]]. apply in_map_iff in Hy' as [[z' c1'] [Ez' Hz']].
      simpl in Ez, Ez'. subst z z'.
      assert (Hnd' : NoDup (map j_jid (map fst post))).
      { rewrite map_map. exact Hnd. }
      apply (nodup_jid_eq (map fst post)); [exact Hnd' | | | exact Ej];
        apply in_map_iff; [exists (y, c1) | exists (y', c1')]; split; auto. }
    pose proof (Hview y y0 Hy Hy0 Ey) as Sy. pose proof (Hview y' y0' Hy' Hy0' Ey') as Sy'.
    destruct (Ok2 y0 y0' Cy Cy' Hne') as [[D1 D2] | [φ12 [φ21 [H1 [H2 [H3 H4]]]]]].
    + left. split; [rewrite <- (dep_same y0 y y0' y' Sy Sy'); exact D1 |
                    rewrite <- (dep_same y0' y' y0 y Sy' Sy); exact D2].
    + right. split.
      * apply (cond_same y0 y y0' y'); [exact Sy | exact Sy' | exists φ12; split; assumption].
      * apply (cond_same y0' y' y0 y); [exact Sy' | exact Sy | exists φ21; split; assumption].
  - (* (A3) *)
    intros m y Hm Hy _ _ Hmy [y0 [Ey Cy]].
    destruct (Hdec m y) as [Hi | Hd]; [right; exact Hi | left].
    assert (Hy0 : In y0 (all_jobs c)) by (apply Hall; apply Hcl; exact Cy).
    pose proof (Hview y y0 Hy Hy0 Ey) as Sy.
    assert (Hd0 : sp_dep spec m y0 = true \/ sp_dep spec y0 m = true).
    { rewrite (dep_same m m y0 y (same_refl m) Sy), (dep_same y0 y m m Sy (same_refl m)). exact Hd. }
    assert (Hb0 : before m y0) by (apply (before_jid m m y y0); [reflexivity | exact (eq_sym Ey) | exact Hmy]).
    assert (Hy0p : In (j_jid y0) (map (fun x => j_jid (fst x)) post)) by (rewrite Ey; exact (Hpost y Hy)).
    destruct (Hwc0 y0 Hy0 (or_intror Hy0p) m Hm Hb0 Hd0)
      as [[m0 [Hm0 [Em Hw]]] | [w [Hw Ht]]].
    + assert (Hm0o : In m0 others) by (apply Hoth; [exact Hm0 | rewrite Em; exact (Hnp m Hm)]).
      exists m0. split; [exact Em |]. destruct Hw as [Ho | [w [Hw Hj]]].
      * apply (cl_trans _ _ _ _ y0); [exact Cy | exact Hm0o | rewrite Em; exact Ho].
      * apply (cl_wait _ _ _ _ y0 w); [exact Cy | exact Hw | exact Hm0o | rewrite Em; exact Hj].
    + exfalso. exact (Ht (Ok3 y0 w Cy Hw)).
Qed.

Lemma facts_core : forall p c post jr1 jr2,
  ids_fresh c -> In p (c_running c) -> c_running c = jr1 ++ p :: jr2 ->
  still_ok spec (c_gstate c) p (jr1 ++ jr2 ++ map fst (c_waiting c)) (c_waiting c) (c_over c) ->
  NoDup (map (fun x => j_jid (fst x)) post) ->
  ~ In (j_jid p) (map (fun x => j_jid (fst x)) post) ->
  (forall y c' y0, In (y, c') post -> In y0 (all_jobs c) -> j_jid y0 = j_jid y -> same y0 y) ->
  waits_at p c post ->
  facts_at before indep_s cond_s p (map fst post) (c_gstate c).
Proof. intros. eapply facts_core_s; eassumption. Qed.

Lemma facts_snapshot : forall B, waits_complete B ->
  forall S cfg es cfg', blk spec S cfg es cfg' B -> ids_fresh cfg ->
  forall pre p c post, B = pre ++ (p, c) :: post ->
  facts_at before indep_s cond_s p (map fst post) (c_gstate c).
Proof.
  intros B Hwc S cfg es cfg' HB Hfresh pre p c post E.
  destruct (blk_suffix _ _ _ _ _ HB Hfresh pre p c post E)
    as [Hfc [[cfg2 Hstep] [Hp [S' [es' Hsuf]]]]].
  destruct (local_still_ok _ _ _ _ Hstep Hp Hfc) as [jr1 [jr2 [Erun Ok]]].
  pose proof (blk_nodup _ _ _ _ _ _ Hsuf) as Hnd. simpl in Hnd.
  apply NoDup_cons_iff in Hnd as [Hpn Hnd].
  apply (facts_core p c post jr1 jr2 Hfc Hp Erun Ok Hnd Hpn).
  - intros y c' y0 Hy Hy0 Ey. exact (blk_views _ _ _ _ _ _ Hsuf Hfc y c' (or_intror Hy) y0 Hy0 Ey).
  - exact (Hwc pre p c post E).
Qed.

End Facts.

(* ================================================================= *)
(** * 4. The Theorem *)
(* ================================================================= *)

Section Main.
Variable spec : sched_spec.
Variable before : job -> job -> Prop.
Hypothesis before_jid : forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' ->
  before a b -> before a' b'.
Hypothesis dep_same : forall a a' b b', same a a' -> same b b' ->
  sp_dep spec a b = sp_dep spec a' b'.

Lemma facts_from_chain : forall cfg' B, chain cfg' B ->
  (forall pre p c post, B = pre ++ (p, c) :: post ->
     facts_at before (indep_s spec) (cond_s spec) p (map fst post) (c_gstate c)) ->
  facts before (indep_s spec) (cond_s spec) (map fst B) (next_state B cfg').
Proof.
  intros cfg' B H. induction H as [| p c B R H IH]; intros Hf; simpl; [constructor |].
  constructor; [exact (Hf [] p c B eq_refl) |].
  intros s' R'. rewrite (runs_seq_det _ _ _ _ R' R). apply IH.
  intros pre p' c' post E. apply (Hf ((p, c) :: pre)). rewrite E. reflexivity.
Qed.

(** A complete serializable execution ends where running its jobs one at
    a time in program order does.  [B] lists the jobs that take a local
    step, with the configuration at their first step; the other jobs
    have nothing to do ([no_local_skip]).  The assumptions are:
    - the wait sets are complete ([waits_complete]);
    - independent jobs commute and do not change each other's conditions
      (soundness of the dependence analysis);
    - each condition is sound (Def. Valid) and the conditions are stable;
    - each job terminates when run alone. *)
Theorem program_order : forall cfg es cfg' B,
  trace spec cfg es cfg' -> terminal cfg' -> contiguous es -> ids_fresh cfg ->
  blk spec [] cfg es cfg' B -> waits_complete spec before B ->
  let U := map fst B in
  (forall a b s s1 s2, In a U -> In b U -> indep_s spec a b ->
     runs_seq [a; b] s s1 -> runs_seq [b; a] s s2 -> s1 = s2) ->
  (forall x a c s s', In x U -> In a U -> In c U -> indep_s spec x a -> runs_seq [x] s s' ->
     (cond_s spec a c s -> cond_s spec a c s') /\ (cond_s spec c a s -> cond_s spec c a s')) ->
  (forall b a s s1 s2, In a U -> In b U -> cond_s spec b a s ->
     runs_seq [b; a] s s1 -> runs_seq [a; b] s s2 -> s1 = s2) ->
  (forall x a b s s', In x U -> In a U -> In b U ->
     cond_s spec a x s -> cond_s spec b x s -> cond_s spec b a s -> runs_seq [x] s s' ->
     cond_s spec b a s') ->
  (forall j s, In j U -> exists s', runs_seq [j] s s') ->
  forall can, Permutation U can -> StronglySorted before can ->
  runs_seq can (c_gstate cfg) (c_gstate cfg').
Proof.
  intros cfg es cfg' B Htr Hterm Hcont Hfresh HB Hwc U Hci Hpi Hcc Hst Htot can Hp Hs.
  destruct (blk_chain spec _ _ _ _ _ HB Hterm Hcont Hfresh (fun a Ha => False_ind _ Ha))
    as [_ [Hstart Hch]].
  rewrite (Hstart (fun a _ Ha => Ha)).
  pose proof (chain_runs _ _ Hch) as RB.
  assert (Hf : facts before (indep_s spec) (cond_s spec) U (next_state B cfg')).
  { apply facts_from_chain; [exact Hch |].
    intros pre p c post E. exact (facts_snapshot spec before before_jid dep_same B Hwc _ _ _ _ HB Hfresh pre p c post E). }
  assert (Hnd : NoDup U).
  { pose proof (blk_nodup _ _ _ _ _ _ HB) as Hn. unfold U.
    apply (NoDup_map_inv j_jid). rewrite map_map. exact Hn. }
  assert (Htot_l : forall l t, incl l U -> exists t', runs_seq l t t').
  { induction l as [| j l IHl]; intros t Hl; [exists t; constructor |].
    destruct (Htot j t (Hl j (or_introl eq_refl))) as [t1 R].
    destruct (IHl t1 (fun y Hy => Hl y (or_intror Hy))) as [t2 R'].
    exists t2. apply runs_seq_cons. exists t1. split; assumption. }
  destruct (Htot_l can (next_state B cfg')) as [t Rc].
  { intros y Hy. apply (Permutation_in _ (Permutation_sym Hp)). exact Hy. }
  assert (E : c_gstate cfg' = t).
  { apply (sort_correct U before (indep_s spec) (cond_s spec)
             (fun a b H => conj (proj2 H) (proj1 H)) Hci Hpi Hcc Hst Htot U
             (next_state B cfg') (c_gstate cfg') can t);
      try assumption; apply incl_refl. }
  rewrite E. exact Rc.
Qed.

End Main.

(* ================================================================= *)
(** * 5. With NCB Specifications *)
(* ================================================================= *)

Section NCBs.
Variable spec : sched_spec.
Variable before : job -> job -> Prop.
Hypothesis before_jid : forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' ->
  before a b -> before a' b'.
Hypothesis dep_same : forall a a' b b', same a a' -> same b b' ->
  sp_dep spec a b = sp_dep spec a' b'.

(** [nb t]: the NCB that the jobs of task t run, for tasks with entries.
    Every entry is valid (Def. Valid) and the specification is stable
    (Def. stable): these are the checks of Sec. 4, done statically. *)
Variable G : is_global.
Variable nb : task_id -> ncb.
Hypothesis Hvalid : forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t').
Hypothesis Hstable : forall tx ta tb φax φbx φba,
  sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx -> sp_cond spec tb ta = Some φba ->
  stable3 (nb tx) (nb ta) (nb tb) φax φbx φba.

(** For NCB jobs, swaps under a condition and stability hold: Def. Valid
    and Def. stable lifted to [runs_seq]. *)
Lemma ncb_comm_cond : forall U,
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  forall b a s s1 s2, In a U -> In b U -> cond_s spec b a s ->
    runs_seq [b; a] s s1 -> runs_seq [a; b] s s2 -> s1 = s2.
Proof.
  intros U Hncb b a s s1 s2 Ha Hb [φ [Hφ Hc]] R1 R2.
  destruct (Hvalid _ _ _ Hφ) as [[_ [W2b [W2a _]]] [_ Hs]].
  pose proof (Hncb b _ _ Hb (or_introl Hφ)) as Jb. pose proof (Hncb a _ _ Ha (or_intror Hφ)) as Ja.
  apply (runs_seq_ncb _ _ _ _ _ Jb) in R1 as [t1 [Rb R1]].
  apply (runs_seq_ncb _ _ _ _ _ Ja) in R1 as [u1 [Ra R1]]. inversion R1; subst.
  apply (runs_seq_ncb _ _ _ _ _ Ja) in R2 as [t2 [Ra' R2]].
  apply (runs_seq_ncb _ _ _ _ _ Jb) in R2 as [u2 [Rb' R2]]. inversion R2; subst.
  exact (sound_comm_cond_shared_eq G _ _ _ W2b W2a Hs _ _ _ _ _ _ _ Rb Ra Ra' Rb' Hc).
Qed.

Lemma ncb_stab : forall U,
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  forall x a b s s', In x U -> In a U -> In b U ->
    cond_s spec a x s -> cond_s spec b x s -> cond_s spec b a s -> runs_seq [x] s s' ->
    cond_s spec b a s'.
Proof.
  intros U Hncb x a b s s' Hx Ha Hb [φax [Hax Cax]] [φbx [Hbx Cbx]] [φba [Hba Cba]] R.
  pose proof (Hncb x _ _ Hx (or_intror Hax)) as Jx.
  apply (runs_seq_ncb _ _ _ _ _ Jx) in R as [s'' [Rx Rn]]. inversion Rn; subst.
  exists φba. split; [exact Hba |].
  exact (Hstable _ _ _ _ _ _ Hax Hbx Hba _ _ _ _ _ Rx Cax Cbx Cba).
Qed.

Corollary program_order_ncb : forall cfg es cfg' B,
  trace spec cfg es cfg' -> terminal cfg' -> contiguous es -> ids_fresh cfg ->
  blk spec [] cfg es cfg' B -> waits_complete spec before B ->
  let U := map fst B in
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  (forall a b s s1 s2, In a U -> In b U -> indep_s spec a b ->
     runs_seq [a; b] s s1 -> runs_seq [b; a] s s2 -> s1 = s2) ->
  (forall x a c s s', In x U -> In a U -> In c U -> indep_s spec x a -> runs_seq [x] s s' ->
     (cond_s spec a c s -> cond_s spec a c s') /\ (cond_s spec c a s -> cond_s spec c a s')) ->
  (forall j s, In j U -> exists s', runs_seq [j] s s') ->
  forall can, Permutation U can -> StronglySorted before can ->
  runs_seq can (c_gstate cfg) (c_gstate cfg').
Proof.
  intros cfg es cfg' B Htr Hterm Hcont Hfresh HB Hwc U Hncb Hci Hpi Htot.
  apply (program_order spec before before_jid dep_same cfg es cfg' B); auto.
  - exact (ncb_comm_cond U Hncb).
  - exact (ncb_stab U Hncb).
Qed.

End NCBs.

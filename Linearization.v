(** Linearization.v — Stage 4 of 5: Linearizations of Serializable Traces

    [runs_seq lin g g']: running the jobs of [lin] one at a time, each from
    its initial local state merged with the current shared state, takes
    shared state g to g'.

    Main result ([linearization]): if a complete trace is serializable
    (the local steps of each job are contiguous, [contiguous]), its jobs
    run one at a time in some order produce exactly the trace's final
    shared state.  This replaces the earlier axiom [linearization_exists],
    which was inconsistent: its job list was unrelated to the execution,
    and the old SC_Local left the new shared state unconstrained.

    [two_job_comm] lifts Def. Valid ([sound_comm_cond]) to two NCB jobs
    run one at a time in either order (Part C of the proof outline). *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Sorting.Permutation.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Jobs.

Open Scope string_scope.
Open Scope nat_scope.
Open Scope list_scope.

(* ================================================================= *)
(** * 1. Sequential Execution of Jobs *)
(* ================================================================= *)

(** What [runs_seq] sees of a job: its code without newJob, its frame,
    and its local state. *)
Definition jview (j : job) : cmd * list var * state :=
  (strip (j_body j), j_frame j, j_lstate j).

Inductive runs_seq : list job -> state -> state -> Prop :=
  | RS_Nil : forall g, runs_seq [] g g
  | RS_Cons : forall j js g0 s' g2,
      ⟨ strip (j_body j) , merge (j_frame j) (j_lstate j) g0 ⟩ ↝* ⟨ SKIP , s' ⟩ ->
      runs_seq js (merge (j_frame j) g0 s') g2 ->
      runs_seq (j :: js) g0 g2.

(* ================================================================= *)
(** * 2. Merge Algebra *)
(* ================================================================= *)

Lemma merge_self : forall D g s, merge D s (merge D g s) = s.
Proof.
  intros D g s. extensionality v. unfold merge. destruct (memb (base v) D); reflexivity.
Qed.

Lemma merge_shadow : forall D g s s', merge D (merge D g s) s' = merge D g s'.
Proof.
  intros D g s s'. extensionality v. unfold merge. destruct (memb (base v) D); reflexivity.
Qed.

Lemma merge_back : forall D g l, merge D g (merge D l g) = g.
Proof.
  intros D g l. extensionality v. unfold merge. destruct (memb (base v) D); reflexivity.
Qed.

(* ================================================================= *)
(** * 3. Properties of runs_seq *)
(* ================================================================= *)

Lemma runs_seq_head_view : forall j j' js g g',
  jview j = jview j' -> runs_seq (j' :: js) g g' -> runs_seq (j :: js) g g'.
Proof.
  intros j j' js g g' Hv H. unfold jview in Hv. injection Hv as Hb Hf Hl.
  inversion H; subst. econstructor.
  - rewrite Hb, Hf, Hl. eassumption.
  - rewrite Hf. assumption.
Qed.

(** A job with nothing left to do can be inserted anywhere ... *)
Lemma runs_seq_insert : forall j pre post g g',
  strip (j_body j) = SKIP ->
  runs_seq (pre ++ post) g g' -> runs_seq (pre ++ j :: post) g g'.
Proof.
  intros j pre. induction pre as [| k pre IH]; intros post g g' Hs H; simpl in *.
  - econstructor; [rewrite Hs; apply MS_Refl |]. rewrite merge_back. exact H.
  - inversion H; subst. econstructor; [eassumption |]. apply IH; assumption.
Qed.

(** ... and removed from anywhere. *)
Lemma runs_seq_remove : forall j pre post g g',
  strip (j_body j) = SKIP ->
  runs_seq (pre ++ j :: post) g g' -> runs_seq (pre ++ post) g g'.
Proof.
  intros j pre. induction pre as [| k pre IH]; intros post g g' Hs H; simpl in *.
  - inversion H as [| ? ? ? s' ? Hrun Hrest]; subst. rewrite Hs in Hrun.
    apply skip_multi_refl in Hrun. subst.
    rewrite merge_back in Hrest. exact Hrest.
  - inversion H; subst. econstructor; [eassumption |]. apply IH; assumption.
Qed.

(* ================================================================= *)
(** * 4. Traces: Auxiliary Facts *)
(* ================================================================= *)

Fixpoint first_local (es : list event) : option job_id :=
  match es with
  | [] => None
  | ELocal a :: _ => Some a
  | _ :: es' => first_local es'
  end.

Lemma contiguous_tail : forall e es, contiguous (e :: es) -> contiguous es.
Proof.
  intros e es H pre mid post a b Heq Hin.
  apply (H (e :: pre) mid post a b); [rewrite Heq; reflexivity | exact Hin].
Qed.

Lemma first_local_mid : forall mid a post,
  (forall b, In (ELocal b) mid -> b = a) ->
  first_local (mid ++ ELocal a :: post) = Some a.
Proof.
  induction mid as [| e mid IH]; intros a post H; simpl; [reflexivity |].
  destruct e; try (apply IH; intros b Hb; apply H; right; exact Hb).
  f_equal. apply H. left. reflexivity.
Qed.

(** If a job steps again later, its next local step is the next local step. *)
Lemma contiguous_next : forall a es,
  contiguous (ELocal a :: es) -> In (ELocal a) es -> first_local es = Some a.
Proof.
  intros a es H Hin. apply in_split in Hin as [mid [post ->]].
  apply first_local_mid. intros b Hb.
  apply (H [] mid post a b); [reflexivity | exact Hb].
Qed.

Definition jids (cfg : config) : list job_id := map j_jid (all_jobs cfg).

Lemma all_jobs_unfold : forall jr jw g T n ov,
  all_jobs {| c_running := jr; c_waiting := jw; c_gstate := g; c_tasks := T;
              c_next := n; c_over := ov |}
  = jr ++ map fst jw.
Proof. reflexivity. Qed.

Ltac aj := repeat rewrite all_jobs_unfold in *; simpl in *;
           repeat rewrite map_app in *; simpl in *.

(** Which jobs a step keeps, changes, adds, and removes, as permutations of
    the job list. *)
Lemma step_shape : forall spec cfg e cfg2,
  config_step spec cfg e cfg2 ->
  c_tasks cfg2 = c_tasks cfg /\
  match e with
  | ELocal a => exists j j' rest,
      Permutation (all_jobs cfg) (j :: rest) /\ Permutation (all_jobs cfg2) (j' :: rest) /\
      j_jid j = a /\ j_jid j' = a /\ j_frame j' = j_frame j /\
      In j (c_running cfg) /\
      ⟨ j_body j , merge (j_frame j) (j_lstate j) (c_gstate cfg) ⟩ ↝
        ⟨ j_body j' , j_lstate j' ⟩ /\
      c_gstate cfg2 = merge (j_frame j) (c_gstate cfg) (j_lstate j') /\
      c_next cfg2 = c_next cfg
  | ETerm a => exists j rest,
      Permutation (all_jobs cfg) (j :: rest) /\ all_jobs cfg2 = rest /\
      j_jid j = a /\ j_body j = SKIP /\
      c_gstate cfg2 = c_gstate cfg /\ c_next cfg2 = c_next cfg
  | EFork a c => exists j j' rest,
      Permutation (all_jobs cfg) (j :: rest) /\
      Permutation (all_jobs cfg2) (j' :: c :: rest) /\
      j_jid j = a /\ j_jid j' = a /\ jview j' = jview j /\
      j_jid c = c_next cfg /\
      c_gstate cfg2 = c_gstate cfg /\ c_next cfg2 = S (c_next cfg)
  | _ => Permutation (all_jobs cfg) (all_jobs cfg2) /\
         c_gstate cfg2 = c_gstate cfg /\ c_next cfg2 = c_next cfg
  end.
Proof.
  intros spec cfg e cfg2 H. destruct H; simpl; split; try reflexivity.
  - (* Local *)
    exists j, {| j_jid := j_jid j; j_tid := j_tid j; j_frame := j_frame j;
                 j_lstate := s'; j_body := body' |}, (jr1 ++ jr2 ++ map fst jw). aj.
    repeat split; try reflexivity.
    + rewrite <- app_assoc. apply Permutation_sym, Permutation_middle.
    + rewrite <- app_assoc. apply Permutation_sym, Permutation_middle.
    + apply in_or_app. right. left. reflexivity.
    + simpl. assumption.
  - (* Terminate *)
    exists j, (jr1 ++ jr2 ++ map fst jw). aj.
    repeat split; try reflexivity; try assumption.
    + rewrite <- app_assoc. apply Permutation_sym, Permutation_middle.
    + rewrite app_assoc. reflexivity.
  - (* WaitNewTask *)
    aj. repeat split; try reflexivity.
  - (* DepElim *)
    aj. repeat split; try reflexivity.
  - (* FinishWait *)
    aj. repeat split; try reflexivity.
    rewrite !app_assoc. apply Permutation_sym, Permutation_middle.
  - (* ForkTask *)
    exists j, {| j_jid := j_jid j; j_tid := j_tid j; j_frame := j_frame j;
                 j_lstate := j_lstate j; j_body := rest |}, (jr1 ++ jr2 ++ map fst jw). aj.
    repeat split; try reflexivity.
    + rewrite <- app_assoc. apply Permutation_sym, Permutation_middle.
    + rewrite <- app_assoc, <- app_comm_cons. apply Permutation_sym.
      apply Permutation_cons_app.
      rewrite !(app_assoc jr1 jr2). apply Permutation_cons_app. reflexivity.
    + unfold jview. simpl. rewrite (head_newjob_strip _ _ _ _ H). reflexivity.
Qed.

Lemma perm_jids : forall l1 l2, Permutation l1 l2 -> Permutation (map j_jid l1) (map j_jid l2).
Proof. intros. apply Permutation_map. assumption. Qed.

Lemma step_fresh : forall spec cfg e cfg2,
  config_step spec cfg e cfg2 -> ids_fresh cfg -> ids_fresh cfg2.
Proof.
  intros spec cfg e cfg2 H [Hnd Hlt].
  pose proof (step_shape _ _ _ _ H) as [_ Hs].
  destruct e as [a0 | a0 | a0 | a0 a1 | a0 | a0 c0]; unfold ids_fresh.
  - destruct Hs as [jx [jy [rest [P1 [P2 [E1 [E2 [_ [_ [_ [_ En]]]]]]]]]]].
    rewrite En. split.
    + eapply Permutation_NoDup; [apply Permutation_sym, perm_jids, P2 |].
      simpl. rewrite E2, <- E1.
      apply (Permutation_NoDup (perm_jids _ _ P1)) in Hnd. exact Hnd.
    + intros k Hk. apply (Permutation_in _ P2) in Hk as [<- | Hk].
      * rewrite E2, <- E1. apply Hlt. apply (Permutation_in _ (Permutation_sym P1)). left; auto.
      * apply Hlt. apply (Permutation_in _ (Permutation_sym P1)). right; auto.
  - destruct Hs as [jx [rest [P1 [-> [_ [_ [_ En]]]]]]]. rewrite En. split.
    + apply (Permutation_NoDup (perm_jids _ _ P1)) in Hnd. apply NoDup_cons_iff in Hnd. apply Hnd.
    + intros k Hk. apply Hlt. apply (Permutation_in _ (Permutation_sym P1)). right; auto.
  - destruct Hs as [P [_ En]]. rewrite En. split.
    + eapply Permutation_NoDup; [apply perm_jids, P | exact Hnd].
    + intros k Hk. apply Hlt. apply (Permutation_in _ (Permutation_sym P)). exact Hk.
  - destruct Hs as [P [_ En]]. rewrite En. split.
    + eapply Permutation_NoDup; [apply perm_jids, P | exact Hnd].
    + intros k Hk. apply Hlt. apply (Permutation_in _ (Permutation_sym P)). exact Hk.
  - destruct Hs as [P [_ En]]. rewrite En. split.
    + eapply Permutation_NoDup; [apply perm_jids, P | exact Hnd].
    + intros k Hk. apply Hlt. apply (Permutation_in _ (Permutation_sym P)). exact Hk.
  - destruct Hs as [jx [jy [rest [P1 [P2 [E1 [E2 [_ [Ec [_ En]]]]]]]]]]. rewrite En.
    apply (Permutation_NoDup (perm_jids _ _ P1)) in Hnd. simpl in Hnd.
    apply NoDup_cons_iff in Hnd as [Hnin Hnd'].
    assert (Hr : forall k, In k rest -> j_jid k < c_next cfg).
    { intros k Hk. apply Hlt. apply (Permutation_in _ (Permutation_sym P1)). right; auto. }
    assert (Hj : j_jid jx < c_next cfg).
    { apply Hlt. apply (Permutation_in _ (Permutation_sym P1)). left; auto. }
    split.
    + eapply Permutation_NoDup; [apply Permutation_sym, perm_jids, P2 |]. simpl.
      constructor; [| constructor; [| exact Hnd']].
      * rewrite E2, <- E1. intros [Hx | Hx].
        -- rewrite Ec in Hx. rewrite Hx in Hj. apply (Nat.lt_irrefl _ Hj).
        -- exact (Hnin Hx).
      * intros Hx. apply in_map_iff in Hx as [k [Hk Hin]].
        apply Hr in Hin. rewrite Hk, Ec in Hin. apply (Nat.lt_irrefl _ Hin).
    + intros k Hk. apply (Permutation_in _ P2) in Hk as [<- | [<- | Hk]].
      * rewrite E2, <- E1. apply Nat.lt_lt_succ_r. exact Hj.
      * rewrite Ec. apply Nat.lt_succ_diag_r.
      * apply Nat.lt_lt_succ_r. apply Hr. exact Hk.
Qed.

Lemma first_local_In : forall es a, first_local es = Some a -> In (ELocal a) es.
Proof.
  induction es as [| e es IH]; simpl; intros a H; [discriminate |].
  destruct e; try (right; apply IH; exact H).
  injection H as ->. left. reflexivity.
Qed.

Lemma nodup_jid_eq : forall l x y,
  NoDup (map j_jid l) -> In x l -> In y l -> j_jid x = j_jid y -> x = y.
Proof.
  induction l as [| k l IH]; simpl; intros x y Hnd Hx Hy He; [contradiction |].
  apply NoDup_cons_iff in Hnd as [Hnin Hnd].
  destruct Hx as [<- | Hx]; destruct Hy as [<- | Hy]; try reflexivity.
  - exfalso. apply Hnin. rewrite He. apply in_map. exact Hy.
  - exfalso. apply Hnin. rewrite <- He. apply in_map. exact Hx.
  - apply IH; assumption.
Qed.

(** A job that takes no local step in a complete trace has nothing left to do. *)
Lemma no_local_skip : forall spec cfg es cfg',
  trace spec cfg es cfg' -> terminal cfg' ->
  forall j, In j (all_jobs cfg) -> ~ In (ELocal (j_jid j)) es -> strip (j_body j) = SKIP.
Proof.
  intros spec cfg es cfg' Htr. induction Htr as [cfg | cfg1 e cfg2 es cfg3 Hstep Htr IH];
    intros Hterm j Hj Hno.
  - destruct Hterm as [Hr Hw]. unfold all_jobs in Hj. rewrite Hr, Hw in Hj. contradiction.
  - pose proof (step_shape _ _ _ _ Hstep) as [_ Hs].
    assert (Hno' : ~ In (ELocal (j_jid j)) es) by (intros H; apply Hno; right; exact H).
    destruct e as [a | a | a | a b | a | a c].
    + destruct Hs as [k [k' [rest [P1 [P2 [E1 _]]]]]].
      apply (Permutation_in _ P1) in Hj as [<- | Hj].
      * exfalso. apply Hno. left. rewrite E1. reflexivity.
      * apply IH; [exact Hterm | | exact Hno'].
        apply (Permutation_in _ (Permutation_sym P2)). right. exact Hj.
    + destruct Hs as [k [rest [P1 [E [_ [Hb _]]]]]].
      apply (Permutation_in _ P1) in Hj as [<- | Hj]; [rewrite Hb; reflexivity |].
      apply IH; [exact Hterm | rewrite E; exact Hj | exact Hno'].
    + destruct Hs as [P _]. apply IH; [exact Hterm | apply (Permutation_in _ P); exact Hj | exact Hno'].
    + destruct Hs as [P _]. apply IH; [exact Hterm | apply (Permutation_in _ P); exact Hj | exact Hno'].
    + destruct Hs as [P _]. apply IH; [exact Hterm | apply (Permutation_in _ P); exact Hj | exact Hno'].
    + destruct Hs as [k [k' [rest [P1 [P2 [E1 [E2 [Hv _]]]]]]]].
      apply (Permutation_in _ P1) in Hj as [<- | Hj].
      * assert (Hk : strip (j_body k') = SKIP).
        { apply IH; [exact Hterm | | rewrite E2, <- E1; exact Hno'].
          apply (Permutation_in _ (Permutation_sym P2)). left. reflexivity. }
        unfold jview in Hv. injection Hv as Hb _ _. rewrite <- Hb. exact Hk.
      * apply IH; [exact Hterm | | exact Hno'].
        apply (Permutation_in _ (Permutation_sym P2)). right. right. exact Hj.
Qed.

(** A job id that steps later is a current job or not yet allocated. *)
Lemma local_ids : forall spec cfg es cfg',
  trace spec cfg es cfg' ->
  forall a, In (ELocal a) es -> In a (jids cfg) \/ c_next cfg <= a.
Proof.
  intros spec cfg es cfg' Htr. induction Htr as [cfg | cfg1 e cfg2 es cfg3 Hstep Htr IH];
    intros x Hin; [contradiction |].
  pose proof (step_shape _ _ _ _ Hstep) as [_ Hs]. unfold jids in *.
  destruct Hin as [He | Hin].
  - subst e. destruct Hs as [k [k' [rest [P1 [_ [E1 [_ [_ [Hk _]]]]]]]]].
    left. rewrite <- E1. apply in_map. unfold all_jobs. apply in_or_app. left. exact Hk.
  - specialize (IH x Hin).
    destruct e as [a | a | a | a b | a | a c].
    + destruct Hs as [k [k' [rest [P1 [P2 [E1 [E2 [_ [_ [_ [_ En]]]]]]]]]]].
      rewrite En in IH. destruct IH as [IH | IH]; [left | right; exact IH].
      apply in_map_iff in IH as [m [<- Hm]]. apply (Permutation_in _ P2) in Hm.
      destruct Hm as [<- | Hm].
      * rewrite E2, <- E1. apply in_map.
        apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity.
      * apply in_map. apply (Permutation_in _ (Permutation_sym P1)). right. exact Hm.
    + destruct Hs as [k [rest [P1 [E [_ [_ [_ En]]]]]]].
      rewrite En, E in IH. destruct IH as [IH | IH]; [left | right; exact IH].
      apply in_map_iff in IH as [m [<- Hm]]. apply in_map.
      apply (Permutation_in _ (Permutation_sym P1)). right. exact Hm.
    + destruct Hs as [P [_ En]]. rewrite En in IH. destruct IH as [IH | IH]; [left | right; exact IH].
      apply in_map_iff in IH as [m [<- Hm]]. apply in_map. apply (Permutation_in _ (Permutation_sym P)). exact Hm.
    + destruct Hs as [P [_ En]]. rewrite En in IH. destruct IH as [IH | IH]; [left | right; exact IH].
      apply in_map_iff in IH as [m [<- Hm]]. apply in_map. apply (Permutation_in _ (Permutation_sym P)). exact Hm.
    + destruct Hs as [P [_ En]]. rewrite En in IH. destruct IH as [IH | IH]; [left | right; exact IH].
      apply in_map_iff in IH as [m [<- Hm]]. apply in_map. apply (Permutation_in _ (Permutation_sym P)). exact Hm.
    + destruct Hs as [k [k' [rest [P1 [P2 [E1 [E2 [_ [Ec [_ En]]]]]]]]]].
      rewrite En in IH. destruct IH as [IH | IH]; [| right; apply le_S_n; apply le_S; exact IH].
      apply in_map_iff in IH as [m [<- Hm]]. apply (Permutation_in _ P2) in Hm.
      destruct Hm as [<- | [<- | Hm]].
      * left. rewrite E2, <- E1. apply in_map. apply (Permutation_in _ (Permutation_sym P1)). left. reflexivity.
      * right. rewrite Ec. apply le_n.
      * left. apply in_map. apply (Permutation_in _ (Permutation_sym P1)). right. exact Hm.
Qed.

Definition has_local (a : job_id) (es : list event) : bool :=
  existsb (fun e => match e with ELocal b => Nat.eqb a b | _ => false end) es.

Lemma has_local_iff : forall a es, has_local a es = true <-> In (ELocal a) es.
Proof.
  intros a es. unfold has_local. rewrite existsb_exists. split.
  - intros [e [He Hb]]. destruct e; try discriminate. apply Nat.eqb_eq in Hb. subst. exact He.
  - intros H. exists (ELocal a). split; [exact H | apply Nat.eqb_refl].
Qed.

(* ================================================================= *)
(** * 5. Serializable Traces Linearize *)
(* ================================================================= *)

(** [lin] is a linearization of the trace: it holds the trace's jobs (as
    created), and running them one at a time gives the final shared state. *)
Definition lin_ok (cfg : config) (es : list event) (cfg' : config) (lin : list job) : Prop :=
  Permutation (map jview (trace_jobs cfg es)) (map jview lin) /\
  runs_seq lin (c_gstate cfg) (c_gstate cfg').

Lemma pv_app_tail : forall l1 l2 F,
  Permutation l1 l2 -> Permutation (map jview (l1 ++ F)) (map jview (l2 ++ F)).
Proof. intros. apply Permutation_map, Permutation_app_tail. assumption. Qed.

(** The invariant, from any point of a complete serializable trace: a
    linearization exists, and the job taking the next local step can be
    put first. *)
Lemma serial_suffix : forall spec cfg es cfg',
  trace spec cfg es cfg' -> terminal cfg' -> contiguous es -> ids_fresh cfg ->
  (exists lin, lin_ok cfg es cfg' lin) /\
  (forall j, In j (all_jobs cfg) -> first_local es = Some (j_jid j) ->
     exists lin, lin_ok cfg es cfg' (j :: lin)).
Proof.
  intros spec cfg es cfg' Htr.
  induction Htr as [cfg | cfg1 e cfg2 es cfg3 Hstep Htr IH]; intros Hterm Hcont Hfresh.
  - destruct Hterm as [Hr Hw].
    assert (Ha : all_jobs cfg = []) by (unfold all_jobs; rewrite Hr, Hw; reflexivity).
    split.
    + exists []. split; [unfold trace_jobs; rewrite Ha; reflexivity | constructor].
    + intros j Hj. rewrite Ha in Hj. contradiction.
  - pose proof (step_fresh _ _ _ _ Hstep Hfresh) as Hfresh2.
    destruct (IH Hterm (contiguous_tail _ _ Hcont) Hfresh2) as [IHA IHB].
    pose proof (step_shape _ _ _ _ Hstep) as [_ Hs].
    unfold lin_ok, trace_jobs in *.
    destruct Hfresh as [Hnd Hlt].
    destruct e as [a | a | a | a b | a | a c]; simpl forked in *; simpl first_local.
    + (* ELocal: job k steps to k' *)
      destruct Hs as [k [k' [rest [P1 [P2 [E1 [E2 [Ef [Hk [Hst [Eg En]]]]]]]]]]].
      assert (Hk1 : In k (all_jobs cfg1))
        by (apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity).
      assert (Hk2 : In k' (all_jobs cfg2))
        by (apply (Permutation_in _ (Permutation_sym P2)); left; reflexivity).
      assert (PA : Permutation (map jview (all_jobs cfg1 ++ forked es))
                               (jview k :: map jview (rest ++ forked es)))
        by (apply (pv_app_tail _ _ _ P1)).
      assert (PB : Permutation (map jview (all_jobs cfg2 ++ forked es))
                               (jview k' :: map jview (rest ++ forked es)))
        by (apply (pv_app_tail _ _ _ P2)).
      assert (Hkey : exists lin,
                 Permutation (map jview (all_jobs cfg1 ++ forked es)) (map jview (k :: lin)) /\
                 runs_seq (k :: lin) (c_gstate cfg1) (c_gstate cfg3)).
      { destruct (has_local a es) eqn:Hloc.
        - (* k steps again: it is next *)
          apply has_local_iff in Hloc.
          pose proof (contiguous_next _ _ Hcont Hloc) as Hfirst.
          rewrite <- E2 in Hfirst.
          destruct (IHB k' Hk2 Hfirst) as [lin' [Pl Rl]].
          rewrite Eg in Rl.
          inversion Rl as [| ? ? ? s'' ? Rk' Rrest]; subst.
          rewrite Ef, merge_self in Rk'. rewrite Ef, merge_shadow in Rrest.
          exists lin'. split.
          + eapply Permutation_trans; [exact PA |]. simpl. apply perm_skip.
            apply (Permutation_cons_inv (a := jview k')).
            eapply Permutation_trans; [apply Permutation_sym, PB | exact Pl].
          + econstructor; [| exact Rrest].
            eapply MS_Step; [apply strip_step; exact Hst | exact Rk'].
        - (* k is done: k' has nothing left *)
          assert (Hno : ~ In (ELocal (j_jid k')) es).
          { rewrite E2. intros H. apply has_local_iff in H. rewrite H in Hloc. discriminate. }
          pose proof (no_local_skip _ _ _ _ Htr Hterm k' Hk2 Hno) as Hsk.
          destruct IHA as [lin' [Pl Rl]].
          assert (Hin : In (jview k') (map jview lin')).
          { apply (Permutation_in _ Pl). apply in_map. apply in_or_app. left. exact Hk2. }
          apply in_map_iff in Hin as [k'' [Hv Hin]].
          apply in_split in Hin as [pre [post ->]].
          assert (Hsk'' : strip (j_body k'') = SKIP).
          { unfold jview in Hv. injection Hv as Hb _ _. rewrite Hb. exact Hsk. }
          apply runs_seq_remove in Rl; [| exact Hsk''].
          exists (pre ++ post). split.
          + eapply Permutation_trans; [exact PA |]. simpl. apply perm_skip.
            apply (Permutation_cons_inv (a := jview k')).
            eapply Permutation_trans; [apply Permutation_sym, PB |].
            eapply Permutation_trans; [exact Pl |].
            rewrite !map_app. simpl. rewrite Hv.
            apply Permutation_sym, Permutation_middle.
          + econstructor.
            * eapply MS_Step; [apply strip_step; exact Hst |]. rewrite Hsk. apply MS_Refl.
            * rewrite <- Eg. exact Rl. }
      split.
      * destruct Hkey as [lin H]. exists (k :: lin). exact H.
      * intros j Hj Hfirst. injection Hfirst as Ha.
        assert (j = k) as ->.
        { apply (nodup_jid_eq (all_jobs cfg1)); try assumption. congruence. }
        exact Hkey.
    + (* ETerm: k terminates *)
      destruct Hs as [k [rest [P1 [E [E1 [Hb [Eg En]]]]]]].
      assert (Hsk : strip (j_body k) = SKIP) by (rewrite Hb; reflexivity).
      assert (PA : Permutation (map jview (all_jobs cfg1 ++ forked es))
                               (jview k :: map jview (all_jobs cfg2 ++ forked es)))
        by (rewrite E; apply (pv_app_tail _ _ _ P1)).
      split.
      * destruct IHA as [lin' [Pl Rl]]. exists (k :: lin'). split.
        -- eapply Permutation_trans; [exact PA |]. simpl. apply perm_skip. exact Pl.
        -- apply (runs_seq_insert k [] lin'); [exact Hsk |]. rewrite <- Eg. exact Rl.
      * intros j Hj Hfirst.
        apply (Permutation_in _ P1) in Hj as [<- | Hj].
        -- exfalso. apply first_local_In in Hfirst.
           destruct (local_ids _ _ _ _ Htr _ Hfirst) as [Hi | Hi].
           ++ unfold jids in Hi. rewrite E in Hi.
              apply (Permutation_NoDup (perm_jids _ _ P1)) in Hnd.
              apply NoDup_cons_iff in Hnd as [Hnin _]. exact (Hnin Hi).
           ++ rewrite En in Hi.
              assert (j_jid k < c_next cfg1) by
                (apply Hlt; apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity).
              lia.
        -- rewrite <- E in Hj. destruct (IHB j Hj Hfirst) as [lin' [Pl Rl]].
           exists (k :: lin'). split.
           ++ eapply Permutation_trans; [exact PA |].
              eapply Permutation_trans; [apply perm_skip; exact Pl |]. apply perm_swap.
           ++ apply (runs_seq_insert k [j] lin'); [exact Hsk |]. rewrite <- Eg. exact Rl.
    + (* EWaitNew *)
      destruct Hs as [P [Eg En]].
      assert (PA : Permutation (map jview (all_jobs cfg1 ++ forked es))
                               (map jview (all_jobs cfg2 ++ forked es))) by (apply pv_app_tail, P).
      split.
      * destruct IHA as [lin' [Pl Rl]]. exists lin'. split; [eapply Permutation_trans; eassumption |].
        rewrite <- Eg. exact Rl.
      * intros j Hj Hfirst. destruct (IHB j (Permutation_in _ P Hj) Hfirst) as [lin' [Pl Rl]].
        exists lin'. split; [eapply Permutation_trans; eassumption |]. rewrite <- Eg. exact Rl.
    + (* EDepElim *)
      destruct Hs as [P [Eg En]].
      assert (PA : Permutation (map jview (all_jobs cfg1 ++ forked es))
                               (map jview (all_jobs cfg2 ++ forked es))) by (apply pv_app_tail, P).
      split.
      * destruct IHA as [lin' [Pl Rl]]. exists lin'. split; [eapply Permutation_trans; eassumption |].
        rewrite <- Eg. exact Rl.
      * intros j Hj Hfirst. destruct (IHB j (Permutation_in _ P Hj) Hfirst) as [lin' [Pl Rl]].
        exists lin'. split; [eapply Permutation_trans; eassumption |]. rewrite <- Eg. exact Rl.
    + (* EFinish *)
      destruct Hs as [P [Eg En]].
      assert (PA : Permutation (map jview (all_jobs cfg1 ++ forked es))
                               (map jview (all_jobs cfg2 ++ forked es))) by (apply pv_app_tail, P).
      split.
      * destruct IHA as [lin' [Pl Rl]]. exists lin'. split; [eapply Permutation_trans; eassumption |].
        rewrite <- Eg. exact Rl.
      * intros j Hj Hfirst. destruct (IHB j (Permutation_in _ P Hj) Hfirst) as [lin' [Pl Rl]].
        exists lin'. split; [eapply Permutation_trans; eassumption |]. rewrite <- Eg. exact Rl.
    + (* EFork: k forks c and continues as k' *)
      destruct Hs as [k [k' [rest [P1 [P2 [E1 [E2 [Hv [Ec [Eg En]]]]]]]]]].
      assert (PA : Permutation (map jview (all_jobs cfg1 ++ c :: forked es))
                               (map jview (all_jobs cfg2 ++ forked es))).
      { eapply Permutation_trans; [apply (pv_app_tail _ _ _ P1) |].
        eapply Permutation_trans; [| apply Permutation_sym, (pv_app_tail _ _ _ P2)].
        simpl. rewrite Hv. apply perm_skip.
        change (jview c :: map jview (rest ++ forked es)) with (map jview (c :: rest ++ forked es)).
        apply Permutation_map. apply Permutation_sym, Permutation_middle. }
      split.
      * destruct IHA as [lin' [Pl Rl]]. exists lin'. split; [eapply Permutation_trans; eassumption |].
        rewrite <- Eg. exact Rl.
      * intros j Hj Hfirst. apply (Permutation_in _ P1) in Hj as [<- | Hj].
        -- assert (Hk2 : In k' (all_jobs cfg2))
             by (apply (Permutation_in _ (Permutation_sym P2)); left; reflexivity).
           rewrite E1, <- E2 in Hfirst.
           destruct (IHB k' Hk2 Hfirst) as [lin' [Pl Rl]].
           exists lin'. split.
           ++ eapply Permutation_trans; [exact PA |]. simpl in *. rewrite <- Hv. exact Pl.
           ++ apply (runs_seq_head_view k k'); [symmetry; exact Hv |]. rewrite <- Eg. exact Rl.
        -- assert (Hj2 : In j (all_jobs cfg2))
             by (apply (Permutation_in _ (Permutation_sym P2)); right; right; exact Hj).
           destruct (IHB j Hj2 Hfirst) as [lin' [Pl Rl]].
           exists lin'. split; [eapply Permutation_trans; eassumption |]. rewrite <- Eg. exact Rl.
Qed.

(** Linearization (Part B of the proof outline): the jobs of a complete
    serializable trace, run one at a time in some order, produce exactly
    the trace's final shared state. *)
Theorem linearization : forall spec cfg es cfg',
  complete_trace spec cfg es cfg' -> contiguous es -> ids_fresh cfg ->
  exists lin,
    Permutation (map jview (trace_jobs cfg es)) (map jview lin) /\
    runs_seq lin (c_gstate cfg) (c_gstate cfg').
Proof.
  intros spec cfg es cfg' [Htr Hterm] Hc Hf.
  destruct (serial_suffix _ _ _ _ Htr Hterm Hc Hf) as [[lin H] _].
  exists lin. exact H.
Qed.

(* ================================================================= *)
(** * 6. Two-Job Commutativity *)
(* ================================================================= *)

(** A job running the NCB [n] from the start. *)
Definition ncb_job (j : job) (n : ncb) : Prop :=
  j_body j = ncb_cmd n /\ j_frame j = frame n /\ no_newjob (n_body n) = true.

Lemma runs_seq_ncb : forall j n js g g',
  ncb_job j n -> runs_seq (j :: js) g g' ->
  exists g1, run_ncb n (j_lstate j) g g1 /\ runs_seq js g1 g'.
Proof.
  intros j n js g g' [Hb [Hf Hn]] H. inversion H as [| ? ? ? s' ? R Rest]; subst.
  rewrite Hb, Hf in *. simpl in R. rewrite strip_id in R by exact Hn.
  exists (merge (frame n) g s'). split; [| exact Rest].
  exists s'. split; [| reflexivity].
  unfold ncb_cmd. exact R.
Qed.

(** Running two NCB jobs in either order produces the same shared state
    (on Vars_gl) when their condition holds: Def. Valid lifted to
    [runs_seq].  This is the swap step of Part C. *)
Lemma two_job_comm : forall G φ f g j1 j2 s0 s2 s2',
  ncb_job j1 f -> ncb_job j2 g ->
  sound_comm_cond G φ f g ->
  cond_eval s0 (j_lstate j1) (j_lstate j2) φ = true ->
  runs_seq [j1; j2] s0 s2 -> runs_seq [j2; j1] s0 s2' ->
  globally_eq G s2 s2'.
Proof.
  intros G φ f g j1 j2 s0 s2 s2' H1 H2 Hs Hφ R12 R21.
  apply (runs_seq_ncb _ _ _ _ _ H1) in R12 as [s1 [Rf R2]].
  apply (runs_seq_ncb _ _ _ _ _ H2) in R2 as [s2a [Rg Rn]]. inversion Rn; subst.
  apply (runs_seq_ncb _ _ _ _ _ H2) in R21 as [s1' [Rg' R1]].
  apply (runs_seq_ncb _ _ _ _ _ H1) in R1 as [s2b [Rf' Rn']]. inversion Rn'; subst.
  exact (Hs _ _ _ _ _ _ _ Rf Rg Rg' Rf' Hφ).
Qed.

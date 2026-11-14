(** Sequential.v — The Sequential Run of the Job-Generating Program

    [program_order] (ProgramOrder.v) ends where running the jobs one at a
    time in program order does, each job as one block.  The sequential
    program interleaves instead: a job runs up to a newJob, the new job's
    whole subtree runs, and then the job continues.  This file closes that
    gap.

    [dfs j g g' kids]: the sequential run of job [j] from shared state [g]:
    up to its next newJob, then the child's subtree, then the rest of [j].
    [kids] are the jobs it spawns, transitively, in the order they are
    spawned (pre-order).

    Main result ([dfs_blocks]): if, at each newJob, the rest of the parent
    commutes with the child's subtree ([swap_ok], assumption (A1) in the
    paper), then the sequential run ends where running [j] and then its
    descendants in pre-order, each as one block, does.

    [dfs_program_order] then composes this with [program_order_ncb]: a
    complete serializable execution ends where the sequential run of its
    initial job does, if the execution's jobs, in program order, are the
    jobs the sequential run spawns (assumed here: [same_jobs]). *)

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

Open Scope string_scope.
Open Scope list_scope.

(* ================================================================= *)
(** * 1. The Sequential Run *)
(* ================================================================= *)

(** The job [j] continuing with [rest] from local state [s]. *)
Definition cont (j : job) (s : state) (rest : cmd) : job :=
  {| j_jid := j_jid j; j_tid := j_tid j; j_frame := j_frame j;
     j_lstate := s; j_body := rest |}.

(** (A1) Running the rest of the parent [jr] before the child's subtree
    [sub], from the state [g1] at the newJob, ends where running it after
    does. *)
Definition swap_ok (sub : list job) (jr : job) (g1 : state) : Prop :=
  forall g', runs_seq (sub ++ [jr]) g1 g' -> runs_seq (jr :: sub) g1 g'.

Section Seq.
Variable T : task_list.

(* BEGIN seq:dfs *)
Inductive dfs : job -> state -> state -> list job -> Prop :=
  (** [j] runs to the end without a newJob. *)
  | DFS_Done : forall j g s',
      ⟨ j_body j , merge (j_frame j) (j_lstate j) g ⟩ ↝* ⟨ SKIP , s' ⟩ ->
      dfs j g (merge (j_frame j) g s') []
  (** [j] runs up to newJob(tid, args); the child, with the parent's
      current values of [args], runs with its subtree; then [j] continues.
      The rest of [j] must commute with the child's subtree. *)
  | DFS_Fork : forall j g b' s1 tid args rest t g2 g3 kids1 kids2,
      ⟨ j_body j , merge (j_frame j) (j_lstate j) g ⟩ ↝* ⟨ b' , s1 ⟩ ->
      head_newjob b' = Some (tid, args, rest) ->
      find_task T tid = Some t ->
      dfs (mk_child 0%nat t args s1) (merge (j_frame j) g s1) g2 kids1 ->
      dfs (cont j s1 rest) g2 g3 kids2 ->
      swap_ok (mk_child 0%nat t args s1 :: kids1) (cont j s1 rest) (merge (j_frame j) g s1) ->
      dfs j g g3 (mk_child 0%nat t args s1 :: kids1 ++ kids2).
(* END seq:dfs *)

(* ================================================================= *)
(** * 2. The Sequential Run Is a Run of Blocks *)
(* ================================================================= *)

(* BEGIN seq:blocks *)
Theorem dfs_blocks : forall j g g' kids,
  dfs j g g' kids -> runs_seq (j :: kids) g g'.
(* END seq:blocks *)
Proof.
  intros j g g' kids H.
  induction H as [j g s' R
                 | j g b' s1 tid args rest t g2 g3 kids1 kids2 R Hh Ht D1 IH1 D2 IH2 Hsw].
  - econstructor; [| constructor].
    change SKIP with (strip SKIP). apply strip_multi. exact R.
  - (* the rest of j, run after the child's subtree *)
    apply runs_seq_cons in IH2 as [gr [Rr Rk2]].
    assert (Rsub : runs_seq ((mk_child 0%nat t args s1 :: kids1) ++ [cont j s1 rest])
                            (merge (j_frame j) g s1) gr)
      by (apply runs_seq_app; exists g2; split; assumption).
    (* ... equals the rest of j run before it *)
    apply Hsw in Rsub.
    inversion Rsub as [| ? ? ? t' ? Rrest Rsub']; subst. simpl in Rrest, Rsub'.
    rewrite merge_self in Rrest. rewrite merge_shadow in Rsub'.
    (* the prefix and the rest of j form j's block *)
    econstructor.
    + eapply multi_step_trans; [apply strip_multi; exact R |].
      rewrite <- (head_newjob_strip _ _ _ _ Hh). exact Rrest.
    + rewrite app_comm_cons. apply runs_seq_app. exists gr. split; [exact Rsub' | exact Rk2].
Qed.

End Seq.

(* ================================================================= *)
(** * 3. Jobs That Do Nothing *)
(* ================================================================= *)

(** A job whose code, without newJob, is SKIP takes no local step: its
    body is SKIP or a single newJob. *)
Definition is_skip (c : cmd) : bool := match c with CSkip => true | _ => false end.

Definition nontrivial (j : job) : bool := negb (is_skip (strip (j_body j))).

Lemma is_skip_true : forall c, is_skip c = true -> c = SKIP.
Proof. intros c H. destruct c; try discriminate. reflexivity. Qed.

Lemma runs_seq_filter : forall l g g',
  runs_seq l g g' -> runs_seq (filter nontrivial l) g g'.
Proof.
  induction l as [| j l IH]; intros g g' H; [exact H |].
  inversion H as [| ? ? ? s' ? R Rest]; subst. simpl.
  unfold nontrivial. destruct (is_skip (strip (j_body j))) eqn:E; simpl.
  - apply is_skip_true in E. rewrite E in R. apply skip_multi_refl in R. subst.
    rewrite merge_back in Rest. apply IH. exact Rest.
  - econstructor; [exact R | apply IH; exact Rest].
Qed.

Lemma runs_seq_views : forall l1 l2 g g',
  map jview l1 = map jview l2 -> runs_seq l2 g g' -> runs_seq l1 g g'.
Proof.
  induction l1 as [| j l1 IH]; intros [| j2 l2] g g' E H; try discriminate; [exact H |].
  assert (Ej : jview j = jview j2) by exact (f_equal (hd (jview j)) E).
  assert (El : map jview l1 = map jview l2) by exact (f_equal (@tl _) E).
  apply (runs_seq_head_view j j2); [exact Ej |].
  inversion H as [| ? ? ? s' ? R Rest]; subst.
  econstructor; [exact R | apply (IH l2); [exact El | exact Rest]].
Qed.

(** Two lists of jobs are the same up to jobs that do nothing. *)
Definition same_jobs (l1 l2 : list job) : Prop :=
  map jview (filter nontrivial l1) = map jview (filter nontrivial l2).

Lemma same_jobs_runs : forall l1 l2 g g1 g2,
  same_jobs l1 l2 -> runs_seq l1 g g1 -> runs_seq l2 g g2 -> g1 = g2.
Proof.
  intros l1 l2 g g1 g2 E R1 R2.
  apply runs_seq_filter in R1. apply runs_seq_filter in R2.
  apply (runs_seq_views _ _ _ _ E) in R2.
  exact (runs_seq_det _ _ _ _ R1 R2).
Qed.

(* ================================================================= *)
(** * 4. Executions End Where the Sequential Run Does *)
(* ================================================================= *)

Section Main.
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

(** The hypotheses of [program_order_ncb], and:
    - [dfs]: the sequential run of the initial job [j0] from the initial
      shared state, in which each parent's rest commutes with each child's
      subtree (A1), ends in [gs] and spawns [kids];
    - [same_jobs]: the execution's jobs in program order are [j0] and
      [kids] ([same_jobs]). *)
Theorem dfs_program_order : forall cfg es cfg' B j0 gs kids,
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
  dfs (c_tasks cfg) j0 (c_gstate cfg) gs kids ->
  forall can, Permutation U can -> StronglySorted before can ->
  same_jobs can (j0 :: kids) ->
  c_gstate cfg' = gs.
Proof.
  intros cfg es cfg' B j0 gs kids Htr Hterm Hcont Hfresh HB Hwc U Hncb Hci Hpi Htot Hdfs
    can Hp Hs Hsame.
  pose proof (program_order_ncb spec before before_jid dep_same G nb Hvalid Hstable
                cfg es cfg' B Htr Hterm Hcont Hfresh HB Hwc Hncb Hci Hpi Htot can Hp Hs) as Rc.
  pose proof (dfs_blocks _ _ _ _ _ Hdfs) as Rs.
  exact (same_jobs_runs _ _ _ _ _ Hsame Rc Rs).
Qed.

End Main.

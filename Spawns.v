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
Require Import Footprint.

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

(** Pre-order runs are deterministic.  (Routine, from [step_det]: a run
    to SKIP and a run to a newJob from the same configuration cannot both
    exist, and two runs to a newJob stop at the same one.) *)
Lemma pre_run_unique : forall j j' g g1 g2 l1 l2,
  jview j = jview j' -> pre_run j g g1 l1 -> pre_run j' g g2 l2 ->
  g1 = g2 /\ map jview l1 = map jview l2.
Admitted.

(** (A1') The sequential run is a pre-order run, under the syntactic
    condition of Footprint.v.  Generalizes [dfs_blocks] and
    [dfs_free_dfs]: the rest of the parent, moved before the child's
    subtree, reads nothing that subtree writes, including the arguments of
    its later newJobs. *)
Theorem dfs_pre_run : forall j g g' kids,
  dfs_free T j g g' kids -> forall w, of_task T w j -> spawn_ok_all T w ->
  pre_run j g g' (j :: kids).
Admitted.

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
  exact (proj1 (pre_run_unique _ _ _ _ _ _ _ _ eq_refl R1 R2)).
Qed.

End Exec.

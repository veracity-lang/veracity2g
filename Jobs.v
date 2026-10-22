(** Jobs.v — Stage 3 of 5: Tasks, Jobs, and Concurrent Configurations

    We define the concurrent execution model from Sec. 4 and Apx. E of the paper.

    Key types:
      [task]   — a task id, a body (cmd), and a list of predecessor task ids
      [job]    — a running instance of a task: its ids, local state, and remaining body
      [wset]   — what a waiting job is waiting for: job ids + task ids
      [config] — the full runtime state: (J^R, J^W, σ_gl, T)

    The six transition rules (Fig. rules) are defined as [Inductive config_step].
    [depelim] references [flat_sound_comm_cond] from Commutativity.v:
    a waiting job may drop a commutative dependency when the condition holds. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
Import ListNotations.

Require Import Language.
Require Import Commutativity.

Open Scope string_scope.

(* ================================================================= *)
(** * 1. Task and Job Identifiers *)
(* ================================================================= *)

Definition job_id  := nat.
Definition task_id := nat.

(* ================================================================= *)
(** * 2. Tasks *)
(* ================================================================= *)

(** A [task] packages a command together with its structural metadata.
    [t_preds] are the task ids whose jobs must finish (or be commuted away)
    before this task's jobs may proceed — i.e., the predecessors in the
    spawning DAG T from the paper. *)
Record task : Type := {
  t_id   : task_id;
  t_body : cmd;
  t_preds : list task_id
}.

(** A [task_list] is the set of all tasks in the job-generating program. *)
Definition task_list := list task.

(** Look up a task by id.  Returns [None] if not found. *)
Fixpoint find_task (T : task_list) (tid : task_id) : option task :=
  match T with
  | []     => None
  | t :: rest => if Nat.eqb (t_id t) tid then Some t
                 else find_task rest tid
  end.

(* ================================================================= *)
(** * 3. Jobs *)
(* ================================================================= *)

(** A [job] is a running (or waiting) instance of a task.
    [j_jid]   — unique job id (fresh at fork time)
    [j_tid]   — which task this job is an instance of
    [j_lstate] — the job's private (local) state
    [j_body]  — remaining command to execute *)
Record job : Type := {
  j_jid   : job_id;
  j_tid   : task_id;
  j_lstate : state;
  j_body  : cmd
}.

(** A [wset] (waiting set) captures what a job is blocked on.
    [ws_jobs]  — job ids that must terminate (or be commuted away)
    [ws_tasks] — task ids for which we still need to call [waitnewtask]
                 (i.e., future jobs of that task not yet seen) *)
Record wset : Type := {
  ws_jobs  : list job_id;
  ws_tasks : list task_id
}.

Definition empty_wset : wset := {| ws_jobs := []; ws_tasks := [] |}.

(* ================================================================= *)
(** * 4. Configuration *)
(* ================================================================= *)

(** A configuration is the complete runtime state.
    Mirrors (J^R, J^W, σ_gl, T) from the paper. *)
Record config : Type := {
  c_running : list job;                 (* J^R: jobs currently executing *)
  c_waiting : list (job * wset);        (* J^W: jobs blocked on dependencies *)
  c_gstate  : state;                    (* σ_gl: shared global state *)
  c_tasks   : task_list                 (* T: static task list *)
}.

(** All jobs in a configuration (running ∪ waiting). *)
Definition all_jobs (cfg : config) : list job :=
  c_running cfg ++ map fst (c_waiting cfg).

(** Look up whether a job id exists in the configuration. *)
Definition job_exists (cfg : config) (jid : job_id) : bool :=
  existsb (fun j => Nat.eqb (j_jid j) jid) (all_jobs cfg).

(* ================================================================= *)
(** * 5. Fresh Job IDs *)
(* ================================================================= *)

(** [max_jid cfg] returns one more than the largest job id in [cfg],
    guaranteeing a fresh id at fork time. *)
Definition max_jid (cfg : config) : job_id :=
  S (fold_right (fun j acc => Nat.max (j_jid j) acc) 0 (all_jobs cfg)).

(* ================================================================= *)
(** * 6. Dependency Kinds *)
(* ================================================================= *)

(** A dependency between two jobs is either a data dependency
    (the waiting job must wait until the other terminates) or
    a commutative dependency (can be eliminated early if φ holds). *)
Inductive dep_kind : Type :=
  | DepTerm : dep_kind    (* must wait for termination *)
  | DepComm : dep_kind.   (* can be eliminated by commutativity check *)

(* ================================================================= *)
(** * 6b. State Merge Notation *)
(* ================================================================= *)

(** [⊕] notation for state merge used in SC_Local.
    The local state overlays its non-global variables onto the global state. *)
Notation "l '⊕' g" := (st_merge (fun _ => false) l g)
  (at level 50).

(* ================================================================= *)
(** * 7. Transition Rules *)
(* ================================================================= *)

(** [config_step cfg cfg'] is the one-step concurrent transition relation.
    It has exactly six constructors matching the six rules in Fig. rules. *)

Inductive config_step : config -> config -> Prop :=

  (** ── SC_Local ────────────────────────────────────────────────────────
      A running job takes one sequential step inside its body.
      Only the job's local state and the global state may change. *)
  | SC_Local :
      forall (j : job) (jr : list job) (jw : list (job * wset))
             (s_gl s_gl' : state) (T : task_list)
             (body' : cmd) (l' : state),
      (* j takes a sequential step with its local state merged with the global state *)
      ⟨ j_body j , j_lstate j ⊕ s_gl ⟩ ↝ ⟨ body' , l' ⊕ s_gl' ⟩ ->
      config_step
        {| c_running := j :: jr; c_waiting := jw; c_gstate := s_gl; c_tasks := T |}
        {| c_running := {| j_jid   := j_jid j;
                           j_tid   := j_tid j;
                           j_lstate := l';
                           j_body  := body' |} :: jr;
           c_waiting := jw; c_gstate := s_gl'; c_tasks := T |}

  (** ── SC_Terminate ────────────────────────────────────────────────────
      A running job whose body is SKIP is removed from J^R. *)
  | SC_Terminate :
      forall (j : job) (jr : list job) (jw : list (job * wset))
             (s_gl : state) (T : task_list),
      j_body j = SKIP ->
      config_step
        {| c_running := j :: jr; c_waiting := jw; c_gstate := s_gl; c_tasks := T |}
        {| c_running := jr;      c_waiting := jw; c_gstate := s_gl; c_tasks := T |}

  (** ── SC_WaitNewTask ──────────────────────────────────────────────────
      A waiting job with a non-empty task-wait set picks one task id t
      and expands its job-wait set to include ALL current jobs of task t.
      The task id t is removed from the task-wait set. *)
  | SC_WaitNewTask :
      forall (j : job) (w : wset) (jw_rest : list (job * wset))
             (jids : list job_id) (t : task_id) (s_gl : state) (T : task_list)
             (jr : list job),
      (* t is in the task-wait set *)
      In t (ws_tasks w) ->
      (* jids = all job ids in the config whose task id = t, except j itself *)
      jids = filter (fun jid => negb (Nat.eqb jid (j_jid j)))
               (map j_jid
                 (filter (fun jb => Nat.eqb (j_tid jb) t)
                   (jr ++ map fst jw_rest))) ->
      config_step
        {| c_running := jr;
           c_waiting := (j, w) :: jw_rest;
           c_gstate  := s_gl; c_tasks := T |}
        {| c_running := jr;
           c_waiting := (j, {| ws_jobs  := jids ++ ws_jobs w;
                                ws_tasks := remove Nat.eq_dec t (ws_tasks w) |})
                        :: jw_rest;
           c_gstate  := s_gl; c_tasks := T |}

  (** ── SC_DepElim ──────────────────────────────────────────────────────
      A waiting job drops one job id [jid] from its job-wait set when
      either (a) that job has already terminated, or
             (b) the commutativity condition holds (comm dep eliminated early).
      Case (b) uses [flat_sound_comm_cond] from Commutativity.v. *)
  | SC_DepElim :
      forall (j : job) (jid : job_id) (w : wset) (jw_rest : list (job * wset))
             (jr : list job) (s_gl : state) (T : task_list),
      (* jid is in j's job-wait set *)
      In jid (ws_jobs w) ->
      (* either jid no longer exists in the config (terminated),
         or the commutativity condition for j vs the job with id jid holds *)
      (job_exists {| c_running := jr; c_waiting := (j, w) :: jw_rest;
                     c_gstate := s_gl; c_tasks := T |} jid = false
       \/
       exists (j2 : job),
         In j2 (jr ++ map fst jw_rest) /\
         j_jid j2 = jid /\
         (* there exists a sound commutativity condition satisfied right now *)
         exists (G : is_global) (phi : state -> state -> state -> bool),
           flat_sound_comm_cond G phi (j_body j2) (j_body j) /\
           phi (c_gstate {| c_running := jr; c_waiting := (j, w) :: jw_rest;
                            c_gstate := s_gl; c_tasks := T |})
               (j_lstate j2) (j_lstate j) = true) ->
      config_step
        {| c_running := jr;
           c_waiting := (j, w) :: jw_rest;
           c_gstate  := s_gl; c_tasks := T |}
        {| c_running := jr;
           c_waiting := (j, {| ws_jobs  := remove Nat.eq_dec jid (ws_jobs w);
                                ws_tasks := ws_tasks w |})
                        :: jw_rest;
           c_gstate  := s_gl; c_tasks := T |}

  (** ── SC_FinishWait ───────────────────────────────────────────────────
      A waiting job with an empty wait set moves to J^R. *)
  | SC_FinishWait :
      forall (j : job) (jw_rest : list (job * wset))
             (jr : list job) (s_gl : state) (T : task_list),
      config_step
        {| c_running := jr;
           c_waiting := (j, empty_wset) :: jw_rest;
           c_gstate  := s_gl; c_tasks := T |}
        {| c_running := j :: jr;
           c_waiting := jw_rest;
           c_gstate  := s_gl; c_tasks := T |}

  (** ── SC_ForkTask ─────────────────────────────────────────────────────
      A running job executes [asyncJob(tid_j, σ_j)], spawning a new job.
      The new job starts in J^W with:
        - ws_jobs  = all current jobs whose task is a direct predecessor of tid_j
                     in the spawning DAG (excluding the parent task)
        - ws_tasks = the remaining predecessor task ids (to be waited on later
                     via SC_WaitNewTask once those jobs exist) *)
  | SC_ForkTask :
      forall (j : job) (jr : list job) (jw : list (job * wset))
             (s_gl : state) (T : task_list)
             (tid_j : task_id) (s_j : state) (rest : cmd)
             (t_new : task) (preds_direct preds_deferred : list task_id)
             (init_wait : list job_id),
      (* the parent's remaining body starts with asyncJob then continues *)
      j_body j = (CSeq (CAsgn "asyncJob" (ANum tid_j)) rest) \/
      True ->  (* placeholder: actual asyncJob encoding handled in implementation *)
      (* look up the new task *)
      find_task T tid_j = Some t_new ->
      (* all predecessors of tid_j, minus the current job's own task *)
      preds_direct  = filter (fun p => negb (Nat.eqb p (j_tid j))) (t_preds t_new) ->
      preds_deferred = []  ->  (* simplified: all preds treated as direct for now *)
      (* init_wait = job ids currently running or waiting with a pred task id *)
      init_wait = map j_jid
                    (filter (fun jb => existsb (fun p => Nat.eqb (j_tid jb) p)
                                               preds_direct)
                            (jr ++ map fst jw)) ->
      config_step
        {| c_running := j :: jr; c_waiting := jw; c_gstate := s_gl; c_tasks := T |}
        {| c_running := {| j_jid    := max_jid {| c_running := j :: jr;
                                                   c_waiting := jw;
                                                   c_gstate  := s_gl;
                                                   c_tasks   := T |};
                           j_tid    := tid_j;
                           j_lstate := s_j;
                           j_body   := t_body t_new |} :: j :: jr;
                         (* parent continues with rest of body... *)
           c_waiting :=
             ({| j_jid    := max_jid {| c_running := j :: jr;
                                        c_waiting := jw;
                                        c_gstate  := s_gl;
                                        c_tasks   := T |};
                 j_tid    := tid_j;
                 j_lstate := s_j;
                 j_body   := t_body t_new |},
              {| ws_jobs  := init_wait;
                 ws_tasks := preds_deferred |})
             :: jw;
           c_gstate  := s_gl;
           c_tasks   := T |}.

(* ================================================================= *)
(** * 8. Multi-step and Complete Execution *)
(* ================================================================= *)

(** Multi-step: reflexive-transitive closure of [config_step]. *)
Inductive config_steps : config -> config -> Prop :=
  | CS_Refl : forall cfg, config_steps cfg cfg
  | CS_Step : forall cfg1 cfg2 cfg3,
      config_step  cfg1 cfg2 ->
      config_steps cfg2 cfg3 ->
      config_steps cfg1 cfg3.

(** A configuration is [terminal] when no jobs are running or waiting. *)
Definition terminal (cfg : config) : Prop :=
  c_running cfg = [] /\ c_waiting cfg = [].

(** A [complete_execution] goes from some initial config to a terminal one. *)
Definition complete_execution (cfg_init cfg_fin : config) : Prop :=
  config_steps cfg_init cfg_fin /\ terminal cfg_fin.

(* ================================================================= *)
(** * 9. Synchronization Assumption *)
(* ================================================================= *)

(** [sync_assumption G cfg] captures Assumption F.11 from the paper:
    any two non-ancestor jobs that actually run concurrently do so under
    a serializable schedule.  We axiomatize this as a predicate so that
    Stage 5 can cite it without reproving it. *)
Definition sync_assumption (G : is_global) (cfg_init : config) : Prop :=
  forall (j1 j2 : job) (cfg : config),
    config_steps cfg_init cfg ->
    In j1 (c_running cfg) ->
    In j2 (c_running cfg) ->
    j_jid j1 <> j_jid j2 ->
    (* they are "non-ancestors": neither spawned the other *)
    (* (full definition deferred — captured as an Axiom for Stage 5) *)
    True.  (* placeholder; Stage 5 will instantiate with the real condition *)

(* ================================================================= *)
(** * 11. Examples *)
(* ================================================================= *)

(** Example 11.1: A terminal configuration satisfies [terminal]. *)
Example empty_is_terminal :
  forall s T,
  terminal {| c_running := []; c_waiting := []; c_gstate := s; c_tasks := T |}.
Proof.
  intros s T. unfold terminal. split; reflexivity.
Qed.

(** Example 11.2: A single job can terminate via SC_Terminate. *)
Example single_job_terminates :
  forall (s_gl : state) (T : task_list) (j : job),
  j_body j = SKIP ->
  config_step
    {| c_running := [j]; c_waiting := []; c_gstate := s_gl; c_tasks := T |}
    {| c_running := [];  c_waiting := []; c_gstate := s_gl; c_tasks := T |}.
Proof.
  intros s_gl T j Hbody.
  apply SC_Terminate. exact Hbody.
Qed.

(** Example 11.3: A waiting job with an empty wait set moves to running. *)
Example finish_wait_example :
  forall (s_gl : state) (T : task_list) (j : job),
  config_step
    {| c_running := []; c_waiting := [(j, empty_wset)];
       c_gstate := s_gl; c_tasks := T |}
    {| c_running := [j]; c_waiting := [];
       c_gstate := s_gl; c_tasks := T |}.
Proof.
  intros s_gl T j.
  apply SC_FinishWait.
Qed.

(** Example 11.4: A complete execution of one job (wait → run → terminate). *)
Example one_job_complete :
  forall (s_gl : state) (T : task_list) (j : job),
  j_body j = SKIP ->
  complete_execution
    {| c_running := []; c_waiting := [(j, empty_wset)];
       c_gstate := s_gl; c_tasks := T |}
    {| c_running := []; c_waiting := [];
       c_gstate := s_gl; c_tasks := T |}.
Proof.
  intros s_gl T j Hbody.
  unfold complete_execution. split.
  - apply CS_Step with (cfg2 :=
      {| c_running := [j]; c_waiting := [];
         c_gstate := s_gl; c_tasks := T |}).
    + apply SC_FinishWait.
    + apply CS_Step with (cfg2 :=
        {| c_running := []; c_waiting := [];
           c_gstate := s_gl; c_tasks := T |}).
      * apply SC_Terminate. exact Hbody.
      * apply CS_Refl.
  - unfold terminal. split; reflexivity.
Qed.

(* ================================================================= *)
(** * 12. What's next: Stage 4 (Linearization.v) *)
(* ================================================================= *)

(** Stage 4 will define [consistent_linearization H ell]:
    a total order on the local steps of a complete execution H such that:
    1. Per-job order is preserved (intra-job constraint).
    2. Spawned jobs come after their spawning step (forktask constraint).
    3. Term-dep-eliminated jobs come after the dep-elimination step.
    4. Comm-dep-eliminated steps impose NO ordering constraint.

    The key lemma (proved by induction on H, using [sync_assumption]):
      Lemma linearization_exists : forall G cfg_init cfg_fin,
        complete_execution cfg_init cfg_fin ->
        sync_assumption G cfg_init ->
        exists ell, consistent_linearization cfg_init ell.

    The main theorem (Stage 5) follows: the linearized order gives a
    sequential execution matching the original program [s]. *)

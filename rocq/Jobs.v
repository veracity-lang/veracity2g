(** Jobs.v — Stage 3 of 5: Tasks, Jobs, and Concurrent Configurations

    We define the concurrent execution model from Sec. 6 and Apx. model of
    the paper.

    Key types:
      [task]   — a task id, a body (cmd), predecessor task ids, and the
                 variables declared in the body
      [job]    — a running instance of a task: its ids, its frame (the
                 variables held locally), local state, and remaining body
      [wset]   — what a waiting job is waiting for: job ids + task ids
      [config] — the runtime state (J^R, J^W, σ_gl, T) plus a counter for
                 fresh job ids

    The six transition rules (Fig. rules) are [config_step], labeled by
    [event]s, so that an execution is a trace of events.  A job's local
    step runs on σ_l ⊕ σ_gl and splits the result as [run_ncb] does
    (Commutativity.v); SC_DepElim evaluates the specification's condition
    on the waiting and the existing job's local states; SC_ForkTask
    executes the newJob statements produced by ReconstructAST (JobGen.v). *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
Import ListNotations.

Require Import Language.
Require Import Commutativity.

Open Scope string_scope.
Open Scope nat_scope.
Open Scope list_scope.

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
    before this task's jobs may proceed — the predecessors in the spawning
    DAG T.  [t_locals] are the variables declared in the body (for an NCB
    task, [n_locals]); together with the passed arguments they form the
    frame of the task's jobs. *)
Record task : Type := {
  t_id     : task_id;
  t_body   : cmd;
  t_preds  : list task_id;
  t_locals : list var
}.

Definition task_list := list task.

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
    [j_frame]  — the variables held by the local state (passed arguments
                 and body locals); everything else is in σ_gl
    [j_lstate] — the job's private (local) state
    [j_body]   — remaining command to execute *)
Record job : Type := {
  j_jid    : job_id;
  j_tid    : task_id;
  j_frame  : list var;
  j_lstate : state;
  j_body   : cmd
}.

(** A [wset] (waiting set) captures what a job is blocked on.
    [ws_jobs]  — job ids that must terminate (or be commuted away)
    [ws_tasks] — task ids for which we still need to call [waitnewtask] *)
Record wset : Type := {
  ws_jobs  : list job_id;
  ws_tasks : list task_id
}.

Definition empty_wset : wset := {| ws_jobs := []; ws_tasks := [] |}.

(* ================================================================= *)
(** * 4. Configuration *)
(* ================================================================= *)

(** (J^R, J^W, σ_gl, T), [c_next], the next fresh job id, and [c_over],
    the jobs each job has overtaken (dropped by its condition rather than
    by termination) and not yet re-checked at its first local step. *)
Record config : Type := {
  c_running : list job;
  c_waiting : list (job * wset);
  c_gstate  : state;
  c_tasks   : task_list;
  c_next    : job_id;
  c_over    : job_id -> list job_id
}.

Definition upd_over (ov : job_id -> list job_id) (k : job_id) (v : list job_id) :=
  fun k' => if Nat.eqb k' k then v else ov k'.

Definition all_jobs (cfg : config) : list job :=
  c_running cfg ++ map fst (c_waiting cfg).

Definition job_exists (cfg : config) (jid : job_id) : bool :=
  existsb (fun j => Nat.eqb (j_jid j) jid) (all_jobs cfg).

(** Job ids are distinct and below the counter. *)
Definition ids_fresh (cfg : config) : Prop :=
  NoDup (map j_jid (all_jobs cfg)) /\
  forall j, In j (all_jobs cfg) -> j_jid j < c_next cfg.

(* ================================================================= *)
(** * 5. Dependency Kinds *)
(* ================================================================= *)

Inductive dep_kind : Type :=
  | DepTerm : dep_kind    (* must wait for termination *)
  | DepComm : dep_kind.   (* can be eliminated by commutativity check *)

(* ================================================================= *)
(** * 6. The Next newJob of a Body *)
(* ================================================================= *)

(** [head_newjob c = Some (tid, args, c')] when the next action of [c] is
    newJob(tid, args) and [c'] is what remains after it. *)
Fixpoint head_newjob (c : cmd) : option (task_id * list var * cmd) :=
  match c with
  | CNewJob t args => Some (t, args, SKIP)
  | CSeq c1 c2 =>
      match head_newjob c1 with
      | Some (t, args, c1') => Some (t, args, CSeq c1' c2)
      | None => None
      end
  | _ => None
  end.

(** Forking does not change what the job itself computes. *)
Lemma head_newjob_strip : forall c t args rest,
  head_newjob c = Some (t, args, rest) -> strip rest = strip c.
Proof.
  induction c; simpl; intros t args rest H; try discriminate.
  - destruct (head_newjob c1) as [[[t' a'] c1'] |] eqn:E; [| discriminate].
    injection H as -> -> <-. simpl. rewrite (IHc1 _ _ _ eq_refl). reflexivity.
  - injection H as -> -> <-. reflexivity.
Qed.

(** The new job of task [t], spawned with arguments [args] by a parent
    whose view of the state is [σ]: σ_j = σ↾args (Apx. model, ForkTask). *)
Definition mk_child (jid : job_id) (t : task) (args : list var) (σ : state) : job :=
  {| j_jid := jid; j_tid := t_id t; j_frame := args ++ t_locals t;
     j_lstate := restrict args σ; j_body := t_body t |}.

(* ================================================================= *)
(** * 7. Events and Transition Rules *)
(* ================================================================= *)

(** Each transition is labeled by the job it concerns.  Only [ELocal]
    changes the shared state. *)
Inductive event : Type :=
  | ELocal    : job_id -> event
  | ETerm     : job_id -> event
  | EWaitNew  : job_id -> event
  | EDepElim  : job_id -> job_id -> event
  | EFinish   : job_id -> event
  | EFork     : job_id -> job -> event.   (* parent id, new job *)

(** What the scheduler is given.
    [sp_cond t t'] — the condition φ under which a job of task t may
      proceed past a job of task t' (the specification entry, oriented
      with t's state first).  Its soundness (Def. Valid) and stability
      (Stability.v) are checked statically; the runtime only evaluates it.
    [sp_dep j j'] — whether the dependence analysis relates the two jobs;
      [false] means they access disjoint data (an assumption, "sound PDG"). *)
Record sched_spec : Type := {
  sp_cond  : task_id -> task_id -> option cond;
  sp_dep   : job -> job -> bool;
  sp_later : task_id -> list task_id
}.

(** [sp_later t] — the tasks a new job of task t waits for only once no
    other job can spawn more of their jobs ({\sc WaitNewTask}), rather
    than on their jobs that exist when it is spawned (the runtime's
    [wait_complete]). *)

(** The tasks [c] may spawn, directly or through the tasks it spawns. *)
Fixpoint nj_targets (c : cmd) : list task_id :=
  match c with
  | CNewJob u _ => [u]
  | CSeq c1 c2 | CIf _ c1 c2 => nj_targets c1 ++ nj_targets c2
  | CWhile _ c1 | CNCB _ _ c1 => nj_targets c1
  | _ => []
  end.

Inductive may_spawn (T : task_list) : cmd -> task_id -> Prop :=
  | MS_dir : forall c t, In t (nj_targets c) -> may_spawn T c t
  | MS_tr : forall c u tu t, In u (nj_targets c) -> find_task T u = Some tu ->
      may_spawn T (t_body tu) t -> may_spawn T c t.

(** A condition that reads only the two jobs' parameters: its value
    does not depend on the shared state. *)
Definition cvar_nogl (v : cvar) : bool := match v with VGl _ => false | _ => true end.

Fixpoint cexp_nogl (e : cexp) : bool :=
  match e with
  | CENum _ => true
  | CEVar v => cvar_nogl v
  | CEArr _ _ => false
  | CEPlus e1 e2 | CEMinus e1 e2 | CEMult e1 e2 | CEDiv e1 e2 | CEMod e1 e2 =>
      cexp_nogl e1 && cexp_nogl e2
  end.

Fixpoint cond_nogl (φ : cond) : bool :=
  match φ with
  | CTrue => true
  | CNot p => cond_nogl p
  | CAnd p q | COr p q => cond_nogl p && cond_nogl q
  | CEq e1 e2 | CLe e1 e2 | CLt e1 e2 => cexp_nogl e1 && cexp_nogl e2
  end.

Lemma ceval_nogl : forall e g1 g2 sf sg, cexp_nogl e = true -> ceval g1 sf sg e = ceval g2 sf sg e.
Proof.
  induction e; simpl; intros g1 g2 sf sg H; try reflexivity; try discriminate;
    try (apply andb_true_iff in H as [H1 H2]; rewrite (IHe1 g1 g2 sf sg H1), (IHe2 g1 g2 sf sg H2); reflexivity).
  destruct c; simpl in *; [discriminate | reflexivity | reflexivity].
Qed.

Lemma cond_eval_nogl : forall φ g1 g2 sf sg, cond_nogl φ = true ->
  cond_eval g1 sf sg φ = cond_eval g2 sf sg φ.
Proof.
  induction φ; simpl; intros g1 g2 sf sg H; try reflexivity;
    try (rewrite (IHφ g1 g2 sf sg H); reflexivity);
    try (apply andb_true_iff in H as [H1 H2];
         first [rewrite (IHφ1 g1 g2 sf sg H1), (IHφ2 g1 g2 sf sg H2)
               | rewrite (ceval_nogl c g1 g2 sf sg H1), (ceval_nogl c0 g1 g2 sf sg H2)];
         reflexivity).
Qed.

(** Two jobs a waiting job has overtaken must be unordered with respect to
    each other: independent, or with their own condition holding in both
    orientations (Counterexample.v shows why). *)
Definition unordered (spec : sched_spec) (g : state) (j1 j2 : job) : Prop :=
  (sp_dep spec j1 j2 = false /\ sp_dep spec j2 j1 = false) \/
  (exists φ12 φ21,
     sp_cond spec (j_tid j1) (j_tid j2) = Some φ12 /\
     cond_eval g (j_lstate j1) (j_lstate j2) φ12 = true /\
     sp_cond spec (j_tid j2) (j_tid j1) = Some φ21 /\
     cond_eval g (j_lstate j2) (j_lstate j1) φ21 = true).

(** Conditions read only the shared names they mention: plain shared
    variables and the arrays they index. *)
Fixpoint cefp (e : cexp) : list var :=
  match e with
  | CENum _ => []
  | CEVar (VGl x) => [x]
  | CEVar _ => []
  | CEArr a e1 => a :: cefp e1
  | CEPlus e1 e2 | CEMinus e1 e2 | CEMult e1 e2 | CEDiv e1 e2 | CEMod e1 e2 => cefp e1 ++ cefp e2
  end.

Fixpoint cfp (φ : cond) : list var :=
  match φ with
  | CTrue => []
  | CNot p => cfp p
  | CAnd p q | COr p q => cfp p ++ cfp q
  | CEq e1 e2 | CLe e1 e2 | CLt e1 e2 => cefp e1 ++ cefp e2
  end.

(** What a job's remaining code writes, outside its frame. *)
Definition rem_writes (x : job) : list var :=
  filter (fun v => negb (memb v (j_frame x))) (writes (j_body x)).

Section Rules.

Variable spec : sched_spec.

(** The jobs a job w runs ahead of: those it overtook, and, closing
    under dependences, every job they still wait for or have themselves
    overtaken.  [others] are the other jobs of the configuration, [jw]
    the waiting ones with their wait sets. *)
Inductive in_closure (ov : job_id -> list job_id) (jw : list (job * wset))
                     (others : list job) (w : job) : job -> Prop :=
  | cl_over : forall j, In j others -> In (j_jid j) (ov (j_jid w)) ->
      in_closure ov jw others w j
  | cl_wait : forall m wm j, in_closure ov jw others w m -> In (m, wm) jw ->
      In j others -> In (j_jid j) (ws_jobs wm) -> in_closure ov jw others w j
  | cl_trans : forall m j, in_closure ov jw others w m ->
      In j others -> In (j_jid j) (ov (j_jid m)) -> in_closure ov jw others w j.

(** Overtaking is still justified for job j in shared state g: its
    condition holds for each job it overtook that still exists, and
    either each of these conditions reads only the two jobs' parameters
    ([fixed_over]: no job can change them), or the jobs of its closure
    are pairwise unordered and none of them is still waiting for a task
    whose jobs may not exist yet. *)
Definition fixed_over (j : job) (others : list job) (ov : job_id -> list job_id) : Prop :=
  forall j2, In j2 others -> In (j_jid j2) (ov (j_jid j)) ->
    exists φ, sp_cond spec (j_tid j) (j_tid j2) = Some φ /\ cond_nogl φ = true.

Definition still_ok (g : state) (j : job) (others : list job) (jw : list (job * wset))
                    (ov : job_id -> list job_id) : Prop :=
  (forall j2, In j2 others -> In (j_jid j2) (ov (j_jid j)) ->
     exists φ, sp_cond spec (j_tid j) (j_tid j2) = Some φ /\
               cond_eval g (j_lstate j) (j_lstate j2) φ = true) /\
  (fixed_over j others ov \/
   ((forall j1 j2, in_closure ov jw others j j1 -> in_closure ov jw others j j2 ->
       j_jid j1 <> j_jid j2 -> unordered spec g j1 j2) /\
    (forall m wm, in_closure ov jw others j m -> In (m, wm) jw -> ws_tasks wm = []))).

Lemma closure_nil : forall ov jw others w j,
  ov (j_jid w) = [] -> ~ in_closure ov jw others w j.
Proof.
  intros ov jw others w j H Hc.
  induction Hc as [j0 _ Hj | m wm j0 _ IH _ _ _ | m j0 _ IH _ _];
    [rewrite H in Hj; exact Hj | exact IH | exact IH].
Qed.

(** A job that overtook nothing needs no re-check. *)
Lemma still_ok_nil : forall g j others jw ov,
  ov (j_jid j) = [] -> still_ok g j others jw ov.
Proof.
  intros g j others jw ov H. split; [| right; split].
  - intros j2 _ Hj. rewrite H in Hj. contradiction.
  - intros j1 j2 Hc. exfalso. exact (closure_nil _ _ _ _ _ H Hc).
  - intros m wm Hc. exfalso. exact (closure_nil _ _ _ _ _ H Hc).
Qed.

(** The other running jobs leave alone what j's re-check reads: their
    remaining code writes no shared name that a condition between j and a
    job it overtook reads, nor, unless those conditions read only the two
    jobs' parameters ([fixed_over]), one between two jobs of its closure. *)
Definition quiet (j : job) (running others : list job) (jw : list (job * wset))
                 (ov : job_id -> list job_id) : Prop :=
  (forall x, In x running -> forall j2 φ, In j2 others -> In (j_jid j2) (ov (j_jid j)) ->
     sp_cond spec (j_tid j) (j_tid j2) = Some φ -> forall v, In v (cfp φ) -> ~ In v (rem_writes x)) /\
  (fixed_over j others ov \/
   forall x, In x running -> forall j1 j2 φ, in_closure ov jw others j j1 -> in_closure ov jw others j j2 ->
     (sp_cond spec (j_tid j1) (j_tid j2) = Some φ \/ sp_cond spec (j_tid j2) (j_tid j1) = Some φ) ->
     forall v, In v (cfp φ) -> ~ In v (rem_writes x)).

(** A job that overtook nothing needs none. *)
Lemma quiet_nil : forall j running others jw ov, ov (j_jid j) = [] -> quiet j running others jw ov.
Proof.
  intros j running others jw ov H. split.
  - intros x _ j2 φ _ Ho. rewrite H in Ho. contradiction.
  - right. intros x _ j1 j2 φ C1. exfalso. exact (closure_nil _ _ _ _ _ H C1).
Qed.

Inductive config_step : config -> event -> config -> Prop :=

  (** ── SC_Local ────────────────────────────────────────────────────────
      A running job takes one sequential step on σ_l ⊕ σ_gl.  The result
      is split as in [run_ncb]: the local state takes it whole (only its
      frame is ever read), and the shared state takes it outside the frame.
      Before its first step, a job that overtook others re-checks that the
      overtaking is still justified in the current state ([still_ok]),
      over the closure of the jobs it overtook, and that the other running
      jobs leave alone what that re-check reads ([quiet]); the step then
      clears its overtaken set. *)
  | SC_Local :
      forall jr1 j jr2 jw g T n ov body' s',
      still_ok g j (jr1 ++ jr2 ++ map fst jw) jw ov ->
      ⟨ j_body j , merge (j_frame j) (j_lstate j) g ⟩ ↝ ⟨ body' , s' ⟩ ->
      quiet j (jr1 ++ jr2) (jr1 ++ jr2 ++ map fst jw) jw ov ->
      config_step
        {| c_running := jr1 ++ j :: jr2; c_waiting := jw; c_gstate := g;
           c_tasks := T; c_next := n; c_over := ov |}
        (ELocal (j_jid j))
        {| c_running := jr1 ++ {| j_jid := j_jid j; j_tid := j_tid j;
                                  j_frame := j_frame j; j_lstate := s';
                                  j_body := body' |} :: jr2;
           c_waiting := jw; c_gstate := merge (j_frame j) g s';
           c_tasks := T; c_next := n; c_over := upd_over ov (j_jid j) [] |}

  (** ── SC_Terminate ──────────────────────────────────────────────────── *)
  | SC_Terminate :
      forall jr1 j jr2 jw g T n ov,
      j_body j = SKIP ->
      config_step
        {| c_running := jr1 ++ j :: jr2; c_waiting := jw; c_gstate := g;
           c_tasks := T; c_next := n; c_over := ov |}
        (ETerm (j_jid j))
        {| c_running := jr1 ++ jr2; c_waiting := jw; c_gstate := g;
           c_tasks := T; c_next := n; c_over := ov |}

  (** ── SC_WaitNewTask ────────────────────────────────────────────────────
      A waiting job picks a task id t from its task-wait set, once no
      other job can spawn a job of t any more, and waits on all current
      jobs of task t. *)
  | SC_WaitNewTask :
      forall jr jw1 j w jw2 t jids g T n ov,
      In t (ws_tasks w) ->
      (forall j', In j' (jr ++ map fst (jw1 ++ jw2)) -> ~ may_spawn T (j_body j') t) ->
      jids = filter (fun jid => negb (Nat.eqb jid (j_jid j)))
               (map j_jid (filter (fun jb => Nat.eqb (j_tid jb) t)
                                  (jr ++ map fst (jw1 ++ jw2)))) ->
      config_step
        {| c_running := jr; c_waiting := jw1 ++ (j, w) :: jw2; c_gstate := g;
           c_tasks := T; c_next := n; c_over := ov |}
        (EWaitNew (j_jid j))
        {| c_running := jr;
           c_waiting := jw1 ++ (j, {| ws_jobs  := jids ++ ws_jobs w;
                                      ws_tasks := remove Nat.eq_dec t (ws_tasks w) |})
                        :: jw2;
           c_gstate := g; c_tasks := T; c_next := n; c_over := ov |}

  (** ── SC_DepElim ──────────────────────────────────────────────────────
      A waiting job j drops [jid] from its job-wait set when that job has
      terminated, or overtakes it: the condition of the entry for j's task
      and jid's task holds on (σ_gl, σ_l, σ_l'), j's state first.
      The overtaken job may be waiting or already running.  Nothing below
      relies on the condition read here: soundness comes from SC_Local's
      re-check at j's first step ([still_ok]), which a serializable trace
      places after every local step of a job that had started.  The rule
      is therefore sound however the runtime decides to overtake, and in
      particular for each --overtake rule of the tool, all of which only
      restrict when this step is taken. *)
  | SC_DepElim :
      forall jr jw1 j w jw2 jid g T n ov over',
      In jid (ws_jobs w) ->
      (job_exists {| c_running := jr; c_waiting := jw1 ++ (j, w) :: jw2;
                     c_gstate := g; c_tasks := T; c_next := n; c_over := ov |} jid = false /\
       over' = ov (j_jid j)
       \/
       exists j2 φ,
         In j2 (jr ++ map fst (jw1 ++ jw2)) /\ j_jid j2 = jid /\
         sp_cond spec (j_tid j) (j_tid j2) = Some φ /\
         cond_eval g (j_lstate j) (j_lstate j2) φ = true /\
         over' = jid :: ov (j_jid j)) ->
      config_step
        {| c_running := jr; c_waiting := jw1 ++ (j, w) :: jw2; c_gstate := g;
           c_tasks := T; c_next := n; c_over := ov |}
        (EDepElim (j_jid j) jid)
        {| c_running := jr;
           c_waiting := jw1 ++ (j, {| ws_jobs  := remove Nat.eq_dec jid (ws_jobs w);
                                      ws_tasks := ws_tasks w |}) :: jw2;
           c_gstate := g; c_tasks := T; c_next := n;
           c_over := upd_over ov (j_jid j) over' |}

  (** ── SC_FinishWait ─────────────────────────────────────────────────── *)
  | SC_FinishWait :
      forall jr jw1 j jw2 g T n ov,
      config_step
        {| c_running := jr; c_waiting := jw1 ++ (j, empty_wset) :: jw2;
           c_gstate := g; c_tasks := T; c_next := n; c_over := ov |}
        (EFinish (j_jid j))
        {| c_running := j :: jr; c_waiting := jw1 ++ jw2;
           c_gstate := g; c_tasks := T; c_next := n; c_over := ov |}

  (** ── SC_ForkTask ─────────────────────────────────────────────────────
      A running job whose next action is newJob(tid, args) spawns a job of
      task tid and continues with the rest of its body.  The new job holds
      the parent's current values of [args] and starts in J^W, waiting on
      all other current jobs whose task is a direct predecessor of tid
      (the runtime also waits on the parent), and on the tasks
      [sp_later tid] (SC_WaitNewTask). *)
  | SC_ForkTask :
      forall jr1 j jr2 jw g T n ov tid args rest t preds init_wait,
      head_newjob (j_body j) = Some (tid, args, rest) ->
      find_task T tid = Some t ->
      preds = t_preds t ->
      init_wait = map j_jid
                    (filter (fun jb => existsb (fun p => Nat.eqb (j_tid jb) p) preds)
                            (jr1 ++ jr2 ++ map fst jw)) ->
      config_step
        {| c_running := jr1 ++ j :: jr2; c_waiting := jw; c_gstate := g;
           c_tasks := T; c_next := n; c_over := ov |}
        (EFork (j_jid j) (mk_child n t args (merge (j_frame j) (j_lstate j) g)))
        {| c_running := jr1 ++ {| j_jid := j_jid j; j_tid := j_tid j;
                                  j_frame := j_frame j; j_lstate := j_lstate j;
                                  j_body := rest |} :: jr2;
           c_waiting := (mk_child n t args (merge (j_frame j) (j_lstate j) g),
                         {| ws_jobs := init_wait; ws_tasks := sp_later spec tid |}) :: jw;
           c_gstate := g; c_tasks := T; c_next := S n;
           c_over := upd_over ov n [] |}.

(* ================================================================= *)
(** * 8. Traces *)
(* ================================================================= *)

Inductive trace : config -> list event -> config -> Prop :=
  | TR_Refl : forall cfg, trace cfg [] cfg
  | TR_Step : forall cfg1 e cfg2 es cfg3,
      config_step cfg1 e cfg2 -> trace cfg2 es cfg3 -> trace cfg1 (e :: es) cfg3.

Definition terminal (cfg : config) : Prop :=
  c_running cfg = [] /\ c_waiting cfg = [].

Definition complete_trace (cfg_init : config) (es : list event) (cfg_fin : config) : Prop :=
  trace cfg_init es cfg_fin /\ terminal cfg_fin.

End Rules.

(** The jobs spawned during a trace, as created. *)
Fixpoint forked (es : list event) : list job :=
  match es with
  | [] => []
  | EFork _ c :: es' => c :: forked es'
  | _ :: es' => forked es'
  end.

(** All jobs of an execution: the initial ones and the spawned ones. *)
Definition trace_jobs (cfg : config) (es : list event) : list job :=
  all_jobs cfg ++ forked es.

(** Serializability (the paper's assumption that lock synthesis admits
    only serializable interleavings), in its simplest form: the local
    steps of each job are contiguous in the trace. *)
Definition contiguous (es : list event) : Prop :=
  forall pre mid post a b,
    es = pre ++ ELocal a :: mid ++ ELocal a :: post ->
    In (ELocal b) mid -> b = a.

(* ================================================================= *)
(** * 9. Examples *)
(* ================================================================= *)

Example empty_is_terminal :
  forall s T n ov,
  terminal {| c_running := []; c_waiting := []; c_gstate := s; c_tasks := T;
              c_next := n; c_over := ov |}.
Proof. intros. split; reflexivity. Qed.

(** A waiting job with an empty wait set runs, and terminates. *)
Example one_job_complete :
  forall spec (s_gl : state) (T : task_list) (j : job) n ov,
  j_body j = SKIP ->
  complete_trace spec
    {| c_running := []; c_waiting := [(j, empty_wset)];
       c_gstate := s_gl; c_tasks := T; c_next := n; c_over := ov |}
    [EFinish (j_jid j); ETerm (j_jid j)]
    {| c_running := []; c_waiting := [];
       c_gstate := s_gl; c_tasks := T; c_next := n; c_over := ov |}.
Proof.
  intros spec s_gl T j n ov Hbody. split; [| split; reflexivity].
  eapply TR_Step.
  - apply (SC_FinishWait spec [] [] j [] s_gl T n ov).
  - eapply TR_Step; [| apply TR_Refl].
    apply (SC_Terminate spec [] j [] [] s_gl T n ov). exact Hbody.
Qed.

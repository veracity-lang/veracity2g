(** Correctness.v — Stage 5 of 5: Correctness of the Execution Model

    The proof outline (Apx. correctness-proof) has three parts:

    Part A (Faithfulness, JobGen.v [faithful]): inlining the job-generating
      program gives back the original program.  Proved.

    Part B (Linearization, Linearization.v [linearization]): a complete
      serializable execution equals running its jobs one at a time in some
      order.  Proved; serializability ([contiguous]) is the paper's
      assumption that lock synthesis admits only serializable interleavings.

    Part C (Canonicalization, ProgramOrder.v [program_order_ncb]): that
      order can be taken to be program order.  Proved, from valid and
      stable entries (the static checks), complete wait sets and an
      independence assumption on the dependence analysis.  What remains
      is that program order is the sequential run of the inlined program
      (§3).

    This file states Part C as the main theorem, Part B as [serializable],
    and instantiates the swap step for the running example. *)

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
Require Import Examples.
Require Import Jobs.
Require Import Linearization.
Require Import Stability.
Require Import ProgramOrder.

Open Scope string_scope.

(* ================================================================= *)
(** * 1. Main Theorem (Parts B and C) *)
(* ================================================================= *)

(** Every complete serializable execution of the scheduler ends in the
    shared state obtained by running its jobs one at a time in program
    order ([before]).

    [B] lists the jobs that take a local step, with the configuration at
    their first step.  The assumptions are:
    - [Hvalid], [Hstable]: every entry of the specification is valid
      (Def. Valid) and the entries are stable (Def. stable), for the NCB
      [nb t] that the jobs of task t run.  These are the static checks.
    - [waits_complete]: the wait sets are complete (soundness of the
      dependence analysis and of the order dependences).
    - Independent jobs commute and do not change each other's conditions.
    - Each job terminates when run alone. *)
Theorem main_theorem :
  forall (spec : sched_spec) (before : job -> job -> Prop) (G : is_global) (nb : task_id -> ncb),
  (forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' -> before a b -> before a' b') ->
  (forall a a' b b', same a a' -> same b b' -> sp_dep spec a b = sp_dep spec a' b') ->
  forall (Hvalid : forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t'))
         (Hstable : forall tx ta tb φax φbx φba,
            sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx ->
            sp_cond spec tb ta = Some φba -> stable3 (nb tx) (nb ta) (nb tb) φax φbx φba),
  forall cfg es cfg' B,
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
  intros spec before G nb Hbj Hds Hvalid Hstable.
  exact (program_order_ncb spec before Hbj Hds G nb Hvalid Hstable).
Qed.

(** Part B alone: serializability.  Every complete serializable execution,
    from a configuration with distinct job ids, has the same final shared
    state as running the execution's jobs one at a time, in some order. *)
Theorem serializable : forall spec cfg_init es cfg_fin,
  complete_trace spec cfg_init es cfg_fin ->
  contiguous es ->
  ids_fresh cfg_init ->
  exists lin,
    Permutation (map jview (trace_jobs cfg_init es)) (map jview lin) /\
    runs_seq lin (c_gstate cfg_init) (c_gstate cfg_fin).
Proof. exact linearization. Qed.

(* ================================================================= *)
(** * 2. The Swap Step for the Running Example *)
(* ================================================================= *)

(** Two jobs of Ex. motivation, f⟨i⟩ and g⟨i'⟩, can be run in either
    order when the condition i != i' || (i == i' && arr[i] > 0) holds. *)
Corollary mot_jobs_commute :
  forall calc compute calc2 calc3 (j1 j2 : job) s0 s2 s2',
  ncb_job j1 (mot_f calc) -> ncb_job j2 (mot_g compute calc2 calc3) ->
  cond_eval s0 (j_lstate j1) (j_lstate j2)
    (Fp "i" != Gp "i" \/ (Fp "i" == Gp "i" /\ "arr" !! (Fp "i") > 0%Z))%cond = true ->
  runs_seq [j1; j2] s0 s2 -> runs_seq [j2; j1] s0 s2' ->
  globally_eq G_mot s2 s2'.
Proof.
  intros calc compute calc2 calc3 j1 j2 s0 s2 s2' H1 H2 Hφ R12 R21.
  destruct (mot_fg calc compute calc2 calc3) as [_ [_ Hs]].
  exact (two_job_comm _ _ _ _ _ _ _ _ _ H1 H2 Hs Hφ R12 R21).
Qed.

(* ================================================================= *)
(** * 3. What Is Proved, and What Remains *)
(* ================================================================= *)

(** Proved (no axioms beyond functional extensionality):

    Language.v       semantics, determinism, evaluators, [strip].
    Commutativity.v  σ_l ⊕ σ_gl, [run_ncb], W1/W2, Def. Valid
                     ([sound_comm_cond]), the [solve_entry] tactic.
    Examples.v       every example of the paper; Fig. psdswp is unsound
                     as written and sound once q is local to f.
    Jobs.v           the six scheduler rules over labeled traces; local
                     steps run on σ_l ⊕ σ_gl; DepElim lets a waiting job
                     overtake a waiting or running job, only if it is
                     unordered with every job already overtaken; the
                     job's first local step re-checks this in the
                     current state, over the closure of the overtaken
                     jobs (what they still wait for or have overtaken).
                     The proofs use only the re-check, so overtaking a
                     running job needs nothing more.
    Linearization.v  Part B ([linearization]) and the swap step
                     ([two_job_comm]).
    Counterexample.v without the unordered premise, a job overtaking two
                     jobs with a sound entry ends in a state program order
                     does not produce.
    Counterexample2.v even with it (and the re-check, a sound dependence
                     analysis, valid and stable entries), a job that the
                     overtaking job does not depend on can run in between
                     and change the overtaken jobs' own condition; the
                     closure rule (Jobs.v, [still_ok]) excludes this.
    Stability.v      stable conditions ([stable3]); Ex. motivation is
                     stable and valid in both orientations.
    Overtake.v       a job overtaking several pairwise unordered jobs with
                     stable conditions ([overtake], [ncb_overtake]).
    JobGen.v         ReconstructAST and Part A ([faithful]).

    Canonical.v      sorting a linearization into program order, given
                     the facts at each job's first step ([sort_correct]).
    ProgramOrder.v   Part C up to program order ([program_order],
                     [program_order_ncb]): a complete serializable
                     execution ends where running its jobs one at a time
                     in program order does.  Assumed: the wait sets are
                     complete ([waits_complete]); independent jobs commute
                     and do not change each other's conditions (soundness
                     of the dependence analysis); each job terminates.
                     Def. Valid and stability are the static checks.

    Remaining: program order = sequential run of the inlined program, then
    [faithful] (Part A).  A parent's code runs on both sides of its
    children in program order, while its job runs as one block.
    Arguments are passed by value, so a non-NCB task that writes a passed
    variable (e.g. Task1's i = i + 1) leaves the shared copy unchanged;
    the statement excludes such variables. *)

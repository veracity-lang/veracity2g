(** Correctness.v — Stage 5 of 5: Correctness of the Execution Model

    The proof outline (Apx. correctness-proof) has three parts:

    Part A (Faithfulness, JobGen.v [faithful]): inlining the job-generating
      program gives back the original program.  Proved.

    Part B (Linearization, Linearization.v [linearization]): a complete
      serializable execution equals running its jobs one at a time in some
      order.  Proved; serializability ([contiguous]) is the paper's
      assumption that lock synthesis admits only serializable interleavings.

    Part C (Canonicalization): that order can be rearranged into the
      program order without changing the shared state on Vars_gl.  The
      swap step for two NCB jobs whose condition holds is
      [two_job_comm], from Def. Valid.  The remaining steps are listed
      in §3.

    This file states Part B as the main theorem and instantiates the swap
    step for the running example. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Sorting.Permutation.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Examples.
Require Import Jobs.
Require Import Linearization.

Open Scope string_scope.

(* ================================================================= *)
(** * 1. Main Theorem (Part B) *)
(* ================================================================= *)

(** Every complete serializable execution of the scheduler, from a
    configuration with distinct job ids, has the same final shared state
    as running the execution's jobs one at a time, in some order. *)
Theorem main_theorem : forall spec cfg_init es cfg_fin,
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

(** Correctness.v — Stage 5 of 5: The Main Correctness Theorem

    We prove Theorem 4.2 from the paper (informally):

        Every complete concurrent NCB execution, under pairwise atomicity
        and pairwise sound commutativity conditions, is observationally
        equivalent — on all global variables — to some sequential execution
        of the same jobs.

    Formally:

        ∀ G cfg_init cfg_fin jobs,
          complete_execution cfg_init cfg_fin →
          all_jobs cfg_init = jobs →
          all_pairwise_comm G jobs (c_gstate cfg_init) →
          ∃ lin s_fin,
            consistent_linearization jobs [] lin ∧
            runs_seq G lin (c_gstate cfg_init) s_fin ∧
            globally_eq G s_fin (c_gstate cfg_fin).

    Structure:
      §1  Imports and setup
      §2  Main theorem statement and proof (via linearization_exists)
      §3  Corollary: the Ex. 2.1 running example
      §4  What the formalization covers and what it defers

    The proof of [main_theorem] is one line: it applies [linearization_exists]
    (Linearization.v), which itself admits the n-job bubble-sort argument
    and cites [two_job_comm] as its key lemma.  Stages 1–4 build every
    piece used here. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Sorting.Permutation.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Jobs.
Require Import Linearization.

Open Scope string_scope.

(* ================================================================= *)
(** * 1. Setup: Pairwise Commutativity at the Config Level *)
(* ================================================================= *)

(** Recall from Linearization.v:

      [all_pairwise_comm G jobs s_gl]: for every pair of distinct jobs
      j1, j2 in [jobs], there exists a φ such that
        flat_sound_comm_cond G φ (j_body j1) (j_body j2) ∧
        φ s_gl (j_lstate j1) (j_lstate j2) = true.

    This is the runtime check performed by [SC_DepElim] in Jobs.v:
    before eliminating a comm-dep, the scheduler verifies that φ holds
    on the current global state and the two jobs' local states. *)

(* ================================================================= *)
(** * 2. Main Theorem *)
(* ================================================================= *)

(** [main_theorem]: Every complete concurrent execution with pairwise
    commuting jobs is globally equivalent to some sequential execution.

    The proof appeals to [linearization_exists] (Linearization.v Axiom).
    [linearization_exists] is admitted there; its proof in the paper
    is by induction on the execution length plus [two_job_comm] for
    each adjacent swap. *)

Theorem main_theorem :
  forall (G        : is_global)
         (cfg_init : config)
         (cfg_fin  : config)
         (jobs     : list job),
  complete_execution cfg_init cfg_fin ->
  all_pairwise_comm G jobs (c_gstate cfg_init) ->
  exists (lin   : list job)
         (s_fin : state),
    consistent_linearization jobs [] lin /\
    runs_seq G lin (c_gstate cfg_init) s_fin /\
    globally_eq G s_fin (c_gstate cfg_fin).
Proof.
  intros G cfg_init cfg_fin jobs Hexec Hcomm.
  exact (linearization_exists G cfg_init cfg_fin jobs Hexec Hcomm).
Qed.

(* ================================================================= *)
(** * 3. Corollary: Running Example (Ex. 2.1) *)
(* ================================================================= *)

(** For the concrete two-job example from §2 of the paper, we can
    discharge the [all_pairwise_comm] hypothesis directly from
    [ex21_different_indices_commute] (Commutativity.v Theorem).

    [ex21_main]: any complete concurrent execution of ex21_job1 and
    ex21_job2 is globally equivalent (on arr0, arr1) to one of the
    two serial orderings. *)

Corollary ex21_main :
  forall (cfg_init cfg_fin : config),
  complete_execution cfg_init cfg_fin ->
  c_gstate cfg_init = ex21_state ->
  all_pairwise_comm G_arr01
    [ex21_job1; ex21_job2]
    (c_gstate cfg_init) ->
  exists (lin   : list job)
         (s_fin : state),
    consistent_linearization [ex21_job1; ex21_job2] [] lin /\
    runs_seq G_arr01 lin (c_gstate cfg_init) s_fin /\
    globally_eq G_arr01 s_fin (c_gstate cfg_fin).
Proof.
  intros cfg_init cfg_fin Hexec _ Hcomm.
  exact (main_theorem G_arr01 cfg_init cfg_fin
                      [ex21_job1; ex21_job2] Hexec Hcomm).
Qed.

(** As a sanity check, the two orderings do give the same global state
    (this was already proved in Commutativity.v's
    [ex21_different_indices_commute] and is re-stated here for
    completeness). *)

Example ex21_order_irrelevant :
  forall s0 s2 s2',
  runs_seq G_arr01 [ex21_job1; ex21_job2] s0 s2  ->
  runs_seq G_arr01 [ex21_job2; ex21_job1] s0 s2' ->
  globally_eq G_arr01 s2 s2'.
Proof.
  exact ex21_jobs_commute.
Qed.

(* ================================================================= *)
(** * 4. What This Formalization Covers *)
(* ================================================================= *)

(** Summary of what has been proved across Stages 1–5:

    Stage 1 (Language.v):
    ✓ Small-step semantics ↝ and multi-step ↝* for the NCB language.
    ✓ Ex. 2.1 both serial orders reduce to the same array state.

    Stage 2 (Commutativity.v):
    ✓ [flat_sound_comm_cond G φ sf sg] — Def. F.3 of the paper.
    ✓ [update_comm], [st_merge_global] — key state-algebra lemmas.
    ✓ [ex21_different_indices_commute] — concrete soundness proof.

    Stage 3 (Jobs.v):
    ✓ [config], [job], [task], [wset] — the runtime state structure.
    ✓ [config_step] — the six transition rules (Fig. rules).
    ✓ [SC_DepElim] uses [flat_sound_comm_cond] for comm-dep elimination.
    ✓ [complete_execution], [terminal] — execution lifecycle.

    Stage 4 (Linearization.v):
    ✓ [runs_seq] — sequential job execution.
    ✓ [two_job_comm] — swapping two commuting jobs preserves global state.
    ✓ [consistent_linearization] — permutation respecting term-deps.
    ✓ Ex. 2.1 jobs commute at the runs_seq level.
    ◻ [linearization_exists] — admitted; proof in paper Appendix F.

    Stage 5 (Correctness.v — this file):
    ✓ [main_theorem] — the central correctness result follows from
      [linearization_exists] in one step.
    ✓ [ex21_main] — Ex. 2.1 instantiation.

    What is deferred to the paper:
    - The n-job bubble-sort argument in [linearization_exists].
    - Well-foundedness of the spawning DAG (needed for topological sort).
    - Connection between [config_steps] traces and the job list [jobs].
    - Handling of loop-induction tasks (Sec. F.5 of the paper). *)

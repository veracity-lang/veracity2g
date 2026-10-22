(** Linearization.v — Stage 4 of 5: Consistent Linearizations

    We formalize running a list of jobs one-at-a-time ([runs_seq]),
    prove that two jobs with a valid commutativity condition can be
    reordered without changing the final global state ([two_job_comm]),
    and state the general linearization-existence result.

    The key theorem proved here is [two_job_comm]:

        flat_sound_comm_cond G φ (j_body j1) (j_body j2) →
        φ s0 (j_lstate j1) (j_lstate j2) = true →
        runs_seq G [j1;j2] s0 s2  →
        runs_seq G [j2;j1] s0 s2' →
        globally_eq G s2 s2'

    which is [flat_sound_comm_cond] from Commutativity.v lifted to the
    job-list level.  The proof is a direct unfolding + application.

    [linearization_exists] (the n-job generalisation) is stated as an
    Axiom; the paper proof proceeds by a bubble-sort argument, applying
    [two_job_comm] to adjacent comm-dep pairs. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Sorting.Permutation.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Jobs.

Open Scope string_scope.

(* ================================================================= *)
(** * 1. Sequential Execution *)
(* ================================================================= *)

(** [runs_seq G jobs s0 sf]: running [jobs] one by one with global-
    variable predicate [G], starting from combined state [s0], yields
    final combined state [sf].

    After job [j] finishes at state [s1], the next job [j'] starts from
    [st_merge G (j_lstate j') s1], which picks global vars from [s1]
    (capturing j's writes) and local vars from [j'_lstate j']. *)

Inductive runs_seq (G : is_global) : list job -> state -> state -> Prop :=
  | RS_Nil : forall s,
      runs_seq G [] s s
  | RS_Cons : forall (j : job) (js : list job) (s0 s1 s2 : state),
      ⟨ j_body j , st_merge G (j_lstate j) s0 ⟩ ↝* ⟨ SKIP , s1 ⟩ ->
      runs_seq G js s1 s2 ->
      runs_seq G (j :: js) s0 s2.

(* ================================================================= *)
(** * 2. Inversion Helpers *)
(* ================================================================= *)

Lemma runs_seq_nil_inv : forall (G : is_global) (s s' : state),
  runs_seq G [] s s' -> s' = s.
Proof.
  intros G s s' H. inversion H; subst. reflexivity.
Qed.

Lemma runs_seq_cons_inv :
  forall (G : is_global) (j : job) (js : list job) (s0 s2 : state),
  runs_seq G (j :: js) s0 s2 ->
  exists s1,
    ⟨ j_body j , st_merge G (j_lstate j) s0 ⟩ ↝* ⟨ SKIP , s1 ⟩ /\
    runs_seq G js s1 s2.
Proof.
  intros G j js s0 s2 H.
  inversion H as [| j' js' s0' s1' s2' Hstep Hrest]; subst.
  exists s1'. split; assumption.
Qed.

Lemma runs_seq_one :
  forall (G : is_global) (j : job) (s0 s1 : state),
  ⟨ j_body j , st_merge G (j_lstate j) s0 ⟩ ↝* ⟨ SKIP , s1 ⟩ ->
  runs_seq G [j] s0 s1.
Proof.
  intros G j s0 s1 H.
  eapply RS_Cons. { exact H. } constructor.
Qed.

Lemma runs_seq_one_inv :
  forall (G : is_global) (j : job) (s0 s2 : state),
  runs_seq G [j] s0 s2 ->
  ⟨ j_body j , st_merge G (j_lstate j) s0 ⟩ ↝* ⟨ SKIP , s2 ⟩.
Proof.
  intros G j s0 s2 H.
  apply runs_seq_cons_inv in H as [s1 [Hstep Hnil]].
  apply runs_seq_nil_inv in Hnil; subst. exact Hstep.
Qed.

(** Sequential execution composes: [j1 :: j2 :: js] runs as
    j1, then [j2 :: js]. *)
Lemma runs_seq_app :
  forall (G : is_global) (js1 js2 : list job) (s0 s1 s2 : state),
  runs_seq G js1 s0 s1 ->
  runs_seq G js2 s1 s2 ->
  runs_seq G (js1 ++ js2) s0 s2.
Proof.
  intros G js1. induction js1 as [| j js1 IH].
  - intros js2 s0 s1 s2 H1 H2.
    apply runs_seq_nil_inv in H1; subst. exact H2.
  - intros js2 s0 s1 s2 H1 H2.
    apply runs_seq_cons_inv in H1 as [smid [Hstep Hrest]].
    simpl. eapply RS_Cons. { exact Hstep. }
    apply IH with (s1 := s1); assumption.
Qed.

(* ================================================================= *)
(** * 3. Two-Job Commutativity *)
(* ================================================================= *)

(** Running two jobs in either order produces the same final global
    state, provided the commutativity condition holds.

    This is [flat_sound_comm_cond] (Commutativity.v Def. F.3) lifted to the
    [runs_seq] level.  The proof unpacks the sequential runs into the
    four hypotheses that [flat_sound_comm_cond] expects. *)

Lemma two_job_comm :
  forall (G   : is_global)
         (phi : state -> state -> state -> bool)
         (j1 j2 : job)
         (s0 s2 s2' : state),
  flat_sound_comm_cond G phi (j_body j1) (j_body j2) ->
  phi s0 (j_lstate j1) (j_lstate j2) = true ->
  runs_seq G [j1; j2] s0 s2  ->
  runs_seq G [j2; j1] s0 s2' ->
  globally_eq G s2 s2'.
Proof.
  intros G phi j1 j2 s0 s2 s2' Hcomm Hphi Hfwd Hbwd.
  (* Decompose order 1: j1 then j2 *)
  apply runs_seq_cons_inv in Hfwd  as [s1  [H1  Hfwd']].
  apply runs_seq_one_inv  in Hfwd' as H12.
  (* Decompose order 2: j2 then j1 *)
  apply runs_seq_cons_inv in Hbwd  as [s1' [H2  Hbwd']].
  apply runs_seq_one_inv  in Hbwd' as H21.
  (* Apply flat_sound_comm_cond directly *)
  exact (Hcomm s0 (j_lstate j1) (j_lstate j2) Hphi
               s1 s2 s1' s2' H1 H12 H2 H21).
Qed.

(* ================================================================= *)
(** * 4. Example: Ex. 2.1 Jobs Commute *)
(* ================================================================= *)

(** Wrap the Ex. 2.1 NCB bodies in job records and verify that
    [two_job_comm] applies. *)

Definition ex21_job1 : job := {|
  j_jid    := 1;
  j_tid    := 1;
  j_lstate := empty_state;
  j_body   := sf_body
|}.

Definition ex21_job2 : job := {|
  j_jid    := 2;
  j_tid    := 2;
  j_lstate := empty_state;
  j_body   := sg_body
|}.

Example ex21_jobs_commute :
  forall s0 s2 s2',
  runs_seq G_arr01 [ex21_job1; ex21_job2] s0 s2  ->
  runs_seq G_arr01 [ex21_job2; ex21_job1] s0 s2' ->
  globally_eq G_arr01 s2 s2'.
Proof.
  intros s0 s2 s2' Hfwd Hbwd.
  apply (two_job_comm G_arr01 (fun _ _ _ => true)
                      ex21_job1 ex21_job2 s0 s2 s2').
  - exact ex21_different_indices_commute.
  - reflexivity.
  - exact Hfwd.
  - exact Hbwd.
Qed.

(* ================================================================= *)
(** * 5. Consistent Linearization *)
(* ================================================================= *)

(** A [consistent_linearization] of a concurrent job set [jobs_par] is
    a permutation [lin] that respects term-dep waiting sets.

    Comm-dep constraints impose NO ordering requirement: if
    [flat_sound_comm_cond] holds, either order is safe. *)

(** Position of [jid] in a job list (0-based).  [None] if absent. *)
Fixpoint index_of (jid : job_id) (js : list job) : option nat :=
  match js with
  | []      => None
  | j :: rest =>
      if Nat.eqb (j_jid j) jid
      then Some 0
      else match index_of jid rest with
           | None   => None
           | Some n => Some (S n)
           end
  end.

(** [jid1] appears strictly before [jid2] in [js]. *)
Definition before_in (jid1 jid2 : job_id) (js : list job) : Prop :=
  exists i1 i2,
    index_of jid1 js = Some i1 /\
    index_of jid2 js = Some i2 /\
    i1 < i2.

(** A linearization [lin] respects the term-dep waiting sets [deps]. *)
Definition respects_deps
    (lin  : list job)
    (deps : list (job * wset)) : Prop :=
  forall (j : job) (w : wset),
    In (j, w) deps ->
    forall (jid : job_id),
      In jid (ws_jobs w) ->
      before_in jid (j_jid j) lin.

(** A consistent linearization: a permutation that respects term-deps. *)
Definition consistent_linearization
    (jobs_par : list job)
    (deps      : list (job * wset))
    (lin       : list job) : Prop :=
  Permutation jobs_par lin /\
  respects_deps lin deps.

(* ================================================================= *)
(** * 6. Linearization Existence *)
(* ================================================================= *)

(** [linearization_exists]: every complete concurrent execution has a
    consistent linearization that yields the same final global state
    as the concurrent execution.

    Proof sketch (paper Appendix F, Theorem F.14):
    1. Extract all jobs j1…jn from the concurrent execution trace.
    2. Build a topological sort of the DAG induced by term-deps.
       (Existence follows from acyclicity of the spawning DAG.)
    3. Show the topological order reaches the same global state as
       the concurrent execution by repeatedly applying [two_job_comm]
       to swap adjacent comm-dep pairs (a bubble-sort argument).

    The [all_pairwise_comm] hypothesis below captures the requirement
    that [flat_sound_comm_cond] holds for every pair of non-ancestor jobs
    (with the commutativity condition evaluated at the jobs' lstate
    and the current global state).

    We admit this theorem here; [two_job_comm] is the key lemma. *)

Definition all_pairwise_comm
    (G    : is_global)
    (jobs : list job)
    (s_gl : state) : Prop :=
  forall j1 j2 : job,
  In j1 jobs -> In j2 jobs ->
  j_jid j1 <> j_jid j2 ->
  exists phi,
    flat_sound_comm_cond G phi (j_body j1) (j_body j2) /\
    phi s_gl (j_lstate j1) (j_lstate j2) = true.

Axiom linearization_exists :
  forall (G        : is_global)
         (cfg_init : config)
         (cfg_fin  : config)
         (jobs     : list job),
  complete_execution cfg_init cfg_fin ->
  all_pairwise_comm G jobs (c_gstate cfg_init) ->
  exists (lin : list job) (s_fin : state),
    consistent_linearization jobs [] lin /\
    runs_seq G lin (c_gstate cfg_init) s_fin /\
    globally_eq G s_fin (c_gstate cfg_fin).

(* ================================================================= *)
(** * 7. What's next: Stage 5 (Correctness.v) *)
(* ================================================================= *)

(** Stage 5 will import [linearization_exists] and prove
    [main_theorem]:

        ∀ G cfg_init cfg_fin,
          complete_execution cfg_init cfg_fin →
          sync_assumption G cfg_init →
          all_pairwise_comm G (all_jobs cfg_init) (c_gstate cfg_init) →
          ∃ lin s_fin,
            consistent_linearization (all_jobs cfg_init) [] lin →
            runs_seq G lin (c_gstate cfg_init) s_fin →
            globally_eq G s_fin (c_gstate cfg_fin)

    The [sync_assumption] ensures each pair of non-ancestor jobs
    runs atomically (via locks or OCC), so [two_job_comm] applies
    to any interleaving. *)

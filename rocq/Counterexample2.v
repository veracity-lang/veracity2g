(** Counterexample2.v — An Independent Job Changing Overtaken Jobs

    The pairwise-unordered rule checks the overtaken jobs' own condition
    when the overtaking job starts.  A job y that the overtaking job does
    not depend on may still run afterwards, before the overtaken jobs, and
    change that condition.

    f⟨k⟩: { if (z > 0) skip else arr[0] = arr[0] - k }   (task F)
    g:    { if (arr[0] > 0) x = 1 }                      (task G)
    y:    { z = -1 }                                     (task Y)
    with the entries  g, f⟨k⟩ : 0 < k && k < arr[0]  and  f, f : z > 0.
    Both are valid and the specification is stable.  y and g access
    disjoint data, so the dependence analysis soundly relates them to
    nothing; y and f, and f and f, are related.

    Program order y; f1⟨3⟩; f2⟨3⟩; g, from arr[0] = 5, z = 1.  Under the
    pairwise-unordered rule, g overtakes f1 and f2 (their own condition
    z > 0 holds), re-checks at its first step, and runs: x = 1.  Then y
    sets z = -1, and f1, f2 both subtract: arr[0] = -1.  Program order
    ends with x = 0.

    The closure rule re-checks the jobs the overtaken jobs still wait
    for as well: f1 waits for y, and y and f1 are not unordered, so g
    may not start before y has terminated ([c2_blocked]). *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import Logic.FunctionalExtensionality.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Jobs.
Require Import Linearization.
Require Import Stability.
Require Import Counterexample.

Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.

(* ================================================================= *)
(** * 1. The Specification *)
(* ================================================================= *)

Definition c2_f : ncb := {|
  n_label := "f"; n_params := ["k"]; n_inputs := []; n_locals := [];
  n_body := IF "z" > 0 THEN SKIP ELSE "arr" <[ 0 ]> ::= "arr" !! 0 - "k" END |}.

Definition c2_g : ncb := {|
  n_label := "g"; n_params := []; n_inputs := []; n_locals := [];
  n_body := IF "arr" !! 0 > 0 THEN "x" ::= 1 ELSE SKIP END |}.

Definition c2_y : ncb := {|
  n_label := "y"; n_params := []; n_inputs := []; n_locals := [];
  n_body := "z" ::= -1 |}.

Definition G_c2 := globals ["arr"; "x"; "z"].

Definition φ_gf : cond := (0 < Gp "k" /\ Gp "k" < "arr" !! 0)%cond.
Definition φ_ff : cond := (Gl "z" > 0)%cond.

Theorem c2_entry_gf : valid_entry G_c2 φ_gf c2_g c2_f.
Proof. solve_entry. Qed.

Theorem c2_entry_ff : valid_entry G_c2 φ_ff c2_f c2_f.
Proof. solve_entry. Qed.

(** [true] is f, [false] is g; there is no entry between two g's. *)
Definition c2_ncb (isf : bool) : ncb := if isf then c2_f else c2_g.
Definition c2_φ (b a : bool) : option cond :=
  match b, a with
  | true, true => Some φ_ff
  | false, true => Some φ_gf
  | true, false => Some (cond_swap φ_gf)
  | false, false => None
  end.

(** Stable: every three NCBs with entries for all three pairs. *)
Theorem c2_stable : forall x a b φax φbx φba,
  c2_φ a x = Some φax -> c2_φ b x = Some φbx -> c2_φ b a = Some φba ->
  stable3 (c2_ncb x) (c2_ncb a) (c2_ncb b) φax φbx φba.
Proof.
  intros [|] [|] [|] ? ? ? H1 H2 H3; simpl in *;
    try discriminate; injection H1 as <-; injection H2 as <-; injection H3 as <-;
    solve_stable.
Qed.

(** y and g access disjoint data: they commute in every state. *)
Theorem c2_yg_commute : forall jy jg s s1 s2,
  ncb_job jy c2_y -> ncb_job jg c2_g ->
  runs_seq [jy; jg] s s1 -> runs_seq [jg; jy] s s2 -> s1 = s2.
Proof.
  intros jy jg s s1 s2 Hy Hg R1 R2.
  apply (runs_seq_ncb _ _ _ _ _ Hy) in R1 as [t1 [Ry R1]].
  apply (runs_seq_ncb _ _ _ _ _ Hg) in R1 as [u1 [Rg R1]]. inversion R1; subst.
  apply (runs_seq_ncb _ _ _ _ _ Hg) in R2 as [t2 [Rg' R2]].
  apply (runs_seq_ncb _ _ _ _ _ Hy) in R2 as [u2 [Ry' R2]]. inversion R2; subst.
  apply run_ncb_lf in Ry, Rg, Rg', Ry'; try reflexivity. subst.
  extensionality l. simpl_state.
  destruct (0 <? s (LElem "arr" 0))%Z; cbv beta;
  repeat match goal with |- context [loc_eqb ?a ?b] => destruct (loc_eqb a b) eqn:? end;
    try reflexivity;
    repeat match goal with H : loc_eqb _ _ = true |- _ => apply loc_eqb_eq in H; subst end;
    simpl in *; congruence.
Qed.

(* ================================================================= *)
(** * 2. The Scheduler Input *)
(* ================================================================= *)

Close Scope Z_scope.

Definition Y_task : task_id := 0.
Definition F_task : task_id := 1.
Definition G_task : task_id := 2.

Definition is_f (t : task_id) : bool := Nat.eqb t F_task.

(** The dependence analysis relates every pair except y and g. *)
Definition c2_spec : sched_spec := {|
  sp_cond := fun t t' =>
    if orb (Nat.eqb t Y_task) (Nat.eqb t' Y_task) then None else c2_φ (is_f t) (is_f t');
  sp_dep := fun j1 j2 =>
    negb (orb (Nat.eqb (j_tid j1) Y_task && Nat.eqb (j_tid j2) G_task)
              (Nat.eqb (j_tid j1) G_task && Nat.eqb (j_tid j2) Y_task));
  sp_later := fun _ => [] |}.

Definition c2_job_y : job := {|
  j_jid := 0; j_tid := Y_task; j_frame := frame c2_y;
  j_lstate := empty_state; j_body := ncb_cmd c2_y |}.

Definition c2_job_f (jid : job_id) : job := {|
  j_jid := jid; j_tid := F_task; j_frame := frame c2_f;
  j_lstate := ("k" !-> 3%Z ; empty_state); j_body := ncb_cmd c2_f |}.

Definition c2_job_g : job := {|
  j_jid := 3; j_tid := G_task; j_frame := frame c2_g;
  j_lstate := empty_state; j_body := ncb_cmd c2_g |}.

Definition c2_s0 : state := (LElem "arr" 0%Z !-> 5%Z ; (LVar "z" !-> 1%Z ; empty_state)).

Definition ws (l : list job_id) : wset := {| ws_jobs := l; ws_tasks := [] |}.

(** y (job 0), f1 (job 1), f2 (job 2), g (job 3), in program order.  The
    f's wait for y and for earlier f's; g waits for the f's, not for y. *)
Definition c2_cfg0 : config := {|
  c_running := [];
  c_waiting := [(c2_job_y, ws []); (c2_job_f 1, ws [0]); (c2_job_f 2, ws [0; 1]);
                (c2_job_g, ws [1; 2])];
  c_gstate := c2_s0; c_tasks := []; c_next := 4; c_over := fun _ => [] |}.

Lemma c2_cfg0_fresh : ids_fresh c2_cfg0.
Proof.
  split; simpl.
  - repeat constructor; simpl; intuition discriminate.
  - intros j Hj. repeat (destruct Hj as [<- | Hj]; [simpl; lia |]). contradiction.
Qed.

(* ================================================================= *)
(** * 3. The Execution, and the Closure Rule *)
(* ================================================================= *)

(** The execution the pairwise-unordered rule allowed: g overtakes f1 and
    f2 (z > 0, so they are unordered), re-checks, and runs; then y sets
    z = -1 and both f's subtract.  It ends with x = 1. *)
Theorem c2_overtaken : forall s,
  runs_seq [c2_job_g; c2_job_y; c2_job_f 1; c2_job_f 2] c2_s0 s -> s "x" = 1%Z.
Proof.
  intros s H.
  inversion H as [| ? ? ? s1 ? R1 H1]; subst.
  inversion H1 as [| ? ? ? s2 ? R2 H2]; subst.
  inversion H2 as [| ? ? ? s3 ? R3 H3]; subst.
  inversion H3 as [| ? ? ? s4 ? R4 H4]; subst.
  inversion H4; subst.
  simpl in R1, R2, R3, R4.
  apply run_loop_free in R1; [| reflexivity].
  apply run_loop_free in R2; [| reflexivity].
  apply run_loop_free in R3; [| reflexivity].
  apply run_loop_free in R4; [| reflexivity].
  subst. vm_compute. reflexivity.
Qed.

(** The configuration after g has overtaken f1 and f2 and started. *)
Definition c2_jw : list (job * wset) :=
  [(c2_job_y, ws []); (c2_job_f 1, ws [0]); (c2_job_f 2, ws [0; 1])].
Definition c2_ov : job_id -> list job_id := upd_over (fun _ => []) 3 [2; 1].

(** The closure rule blocks g's first step: f1 still waits for y, so y is
    in the closure, and y and f1 are not unordered.  g has to wait until
    y has terminated. *)
Theorem c2_blocked : forall s,
  ~ still_ok c2_spec s c2_job_g ([] ++ [] ++ map fst c2_jw) c2_jw c2_ov.
Proof.
  intros s [_ [Fix | [H _]]].
  { (* g's condition for f reads arr[0], so it is not parameter-only *)
    destruct (Fix (c2_job_f 1) ltac:(simpl; tauto) ltac:(vm_compute; tauto)) as [φ [Hφ Hn]].
    vm_compute in Hφ. injection Hφ as <-. vm_compute in Hn. discriminate. }
  assert (Hf : in_closure c2_ov c2_jw ([] ++ [] ++ map fst c2_jw) c2_job_g (c2_job_f 1)).
  { apply cl_over; [simpl; tauto | vm_compute; tauto]. }
  assert (Hy : in_closure c2_ov c2_jw ([] ++ [] ++ map fst c2_jw) c2_job_g c2_job_y).
  { apply (cl_wait _ _ _ _ (c2_job_f 1) (ws [0])); [exact Hf | simpl; tauto | simpl; tauto | simpl; tauto]. }
  destruct (H _ _ Hy Hf ltac:(discriminate)) as [[Hd _] | [φ12 [φ21 [Hc _]]]].
  - vm_compute in Hd. discriminate.
  - vm_compute in Hc. discriminate.
Qed.

(** Program order y; f1; f2; g ends with x = 0. *)
Theorem c2_program_order : forall s,
  runs_seq [c2_job_y; c2_job_f 1; c2_job_f 2; c2_job_g] c2_s0 s -> s "x" = 0%Z.
Proof.
  intros s H.
  inversion H as [| ? ? ? s1 ? R1 H1]; subst.
  inversion H1 as [| ? ? ? s2 ? R2 H2]; subst.
  inversion H2 as [| ? ? ? s3 ? R3 H3]; subst.
  inversion H3 as [| ? ? ? s4 ? R4 H4]; subst.
  inversion H4; subst.
  simpl in R1, R2, R3, R4.
  apply run_loop_free in R1; [| reflexivity].
  apply run_loop_free in R2; [| reflexivity].
  apply run_loop_free in R3; [| reflexivity].
  apply run_loop_free in R4; [| reflexivity].
  subst. vm_compute. reflexivity.
Qed.

(** Summary: valid and stable entries and a sound dependence analysis
    (y and g commute in every state); running g before y, f1, f2 ends in
    a state program order does not produce, and the closure rule forbids
    it. *)
Theorem independent_job_breaks_overtaking :
  valid_entry G_c2 φ_gf c2_g c2_f /\ valid_entry G_c2 φ_ff c2_f c2_f /\
  (forall x a b φax φbx φba,
     c2_φ a x = Some φax -> c2_φ b x = Some φbx -> c2_φ b a = Some φba ->
     stable3 (c2_ncb x) (c2_ncb a) (c2_ncb b) φax φbx φba) /\
  (forall s, runs_seq [c2_job_g; c2_job_y; c2_job_f 1; c2_job_f 2] c2_s0 s -> s "x" = 1%Z) /\
  (forall s, runs_seq [c2_job_y; c2_job_f 1; c2_job_f 2; c2_job_g] c2_s0 s -> s "x" = 0%Z) /\
  (forall s, ~ still_ok c2_spec s c2_job_g ([] ++ [] ++ map fst c2_jw) c2_jw c2_ov).
Proof.
  exact (conj c2_entry_gf (conj c2_entry_ff (conj c2_stable
           (conj c2_overtaken (conj c2_program_order c2_blocked))))).
Qed.

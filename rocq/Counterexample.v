(** Counterexample.v — A Job That Overtakes Two Jobs

    Under the current scheduler rules, a waiting job g may drop its
    dependences on several jobs f1, f2 by DepElim, each time because the
    entry's condition φ holds in the current shared state.  Def. Valid
    only says that g commutes with *one* f from a state where φ holds.
    When f1 changes what φ reads, the condition checked for f2 is stale
    by the time f2 runs in program order.

    Here f⟨k⟩: { arr[0] = arr[0] - k } and g: { if (arr[0] > 0) x = 1 },
    with the sound entry  g, f⟨k⟩ : 0 < k && k < arr[0].
    From arr[0] = 5, both f1⟨3⟩ and f2⟨3⟩ satisfy φ, so g may overtake
    each of them; running g first ends with x = 1, while program order
    f1; f2; g ends with x = 0.

    SC_Local's re-check requires the jobs g overtook to be pairwise
    unordered, since g's condition reads arr[0] (it does not read only
    parameters).  f1 and f2 both write arr[0] and have no entry, so they
    are not unordered ([cx_blocked]), and g may not take its first step
    while both exist ([cx_blocked_recheck]).  The execution is still
    possible if the dependence analysis wrongly reports f1 and f2 as
    independent ([cx_execution]), which is why soundness of the analysis
    is assumed. *)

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

Open Scope string_scope.
Open Scope list_scope.

(* ================================================================= *)
(** * 1. Running a Job's Whole Body *)
(* ================================================================= *)

Lemma trace_app : forall spec c1 es1 c2 es2 c3,
  trace spec c1 es1 c2 -> trace spec c2 es2 c3 -> trace spec c1 (es1 ++ es2) c3.
Proof.
  intros spec c1 es1 c2 es2 c3 H1 H2.
  induction H1; simpl; [exact H2 | econstructor; [eassumption | auto]].
Qed.

(** A running job that runs its body to the end takes a block of local
    steps; the shared state ends as in [run_ncb]. *)
Lemma upd_over_idem : forall ov k v, upd_over (upd_over ov k v) k v = upd_over ov k v.
Proof.
  intros ov k v. extensionality k'. unfold upd_over. destruct (Nat.eqb k' k); reflexivity.
Qed.

Lemma local_run : forall spec c st c' st',
  ⟨ c , st ⟩ ↝* ⟨ c' , st' ⟩ -> c' = SKIP -> c <> SKIP ->
  forall jr1 j jr2 jw g T n ov,
  j_body j = c -> merge (j_frame j) (j_lstate j) g = st ->
  still_ok spec g j (jr1 ++ jr2 ++ map fst jw) jw ov ->
  quiet spec j (jr1 ++ jr2) (jr1 ++ jr2 ++ map fst jw) jw ov ->
  exists m l',
    trace spec
      {| c_running := jr1 ++ j :: jr2; c_waiting := jw; c_gstate := g;
         c_tasks := T; c_next := n; c_over := ov |}
      (repeat (ELocal (j_jid j)) m)
      {| c_running := jr1 ++ {| j_jid := j_jid j; j_tid := j_tid j; j_frame := j_frame j;
                                j_lstate := l'; j_body := SKIP |} :: jr2;
         c_waiting := jw; c_gstate := merge (j_frame j) g st';
         c_tasks := T; c_next := n; c_over := upd_over ov (j_jid j) [] |}.
Proof.
  intros spec c st c' st' H. induction H as [c st | c1 s1 c2 s2 c3 s3 Hs Hm IH];
    intros Hc Hne jr1 j jr2 jw g T n ov Hb Hst Hok Hq.
  - subst. contradiction.
  - set (j1 := {| j_jid := j_jid j; j_tid := j_tid j; j_frame := j_frame j;
                  j_lstate := s2; j_body := c2 |}).
    assert (Step : config_step spec
      {| c_running := jr1 ++ j :: jr2; c_waiting := jw; c_gstate := g;
         c_tasks := T; c_next := n; c_over := ov |}
      (ELocal (j_jid j))
      {| c_running := jr1 ++ j1 :: jr2; c_waiting := jw; c_gstate := merge (j_frame j) g s2;
         c_tasks := T; c_next := n; c_over := upd_over ov (j_jid j) [] |}).
    { apply SC_Local; [exact Hok | rewrite Hb, Hst; exact Hs | exact Hq]. }
    assert (Hd : c2 = SKIP \/ c2 <> SKIP) by (destruct c2; [left; reflexivity | right; discriminate ..]).
    destruct Hd as [-> | Hd].
    + subst c3. apply skip_multi_refl in Hm. subst s3.
      exists 1, s2. econstructor; [exact Step | constructor].
    + destruct (IH Hc Hd jr1 j1 jr2 jw (merge (j_frame j) g s2) T n
                   (upd_over ov (j_jid j) []) eq_refl) as [m [l' Htr]].
      * simpl. apply merge_self.
      * apply still_ok_nil. simpl. unfold upd_over. rewrite Nat.eqb_refl. reflexivity.
      * apply quiet_nil. simpl. unfold upd_over. rewrite Nat.eqb_refl. reflexivity.
      * exists (S m), l'. simpl. econstructor; [exact Step |].
        simpl in Htr. rewrite merge_shadow, upd_over_idem in Htr. exact Htr.
Qed.

(* ================================================================= *)
(** * 2. Contiguity of Block Traces *)
(* ================================================================= *)

Lemma first_local_split : forall l1 l2 a b,
  first_local (l1 ++ l2) = Some a -> In (ELocal b) l1 ->
  exists p q, l1 = p ++ ELocal a :: q /\ (b = a \/ In (ELocal b) q).
Proof.
  induction l1 as [| e l1 IH]; simpl; intros l2 a b Hf Hb; [contradiction |].
  destruct e as [c | c | c | c d | c | c d].
  2-6: destruct Hb as [Hb | Hb]; [discriminate |];
       destruct (IH _ _ _ Hf Hb) as [p [q [-> Hq]]];
       match goal with |- exists _ _, ?h :: _ = _ /\ _ => exists (h :: p), q end;
       split; [reflexivity | exact Hq].
  injection Hf as ->. exists [], l1. split; [reflexivity |].
  destruct Hb as [Hb | Hb]; [injection Hb as ->; left | right]; auto.
Qed.

Lemma contiguous_nil : contiguous [].
Proof. intros pre mid post a b H. destruct pre; discriminate. Qed.

Lemma contiguous_cons : forall e es, contiguous es ->
  (forall a, e = ELocal a -> In (ELocal a) es -> first_local es = Some a) ->
  contiguous (e :: es).
Proof.
  intros e es Hc He pre mid post a b Heq Hb.
  destruct pre as [| e' pre]; simpl in Heq.
  - injection Heq as -> Hes.
    assert (Hf : first_local es = Some a).
    { apply He; [reflexivity |]. rewrite Hes. apply in_or_app. right. left. reflexivity. }
    rewrite Hes in Hf.
    destruct (first_local_split _ _ _ _ Hf Hb) as [p [q [-> [-> | Hq]]]]; [reflexivity |].
    apply (Hc p q post a b); [rewrite Hes, <- app_assoc; reflexivity | exact Hq].
  - injection Heq as -> Hes. exact (Hc pre mid post a b Hes Hb).
Qed.

Lemma contiguous_other : forall e es,
  contiguous es -> (forall a, e <> ELocal a) -> contiguous (e :: es).
Proof.
  intros e es Hc He. apply contiguous_cons; [exact Hc |].
  intros a Ha. exfalso. exact (He a Ha).
Qed.

Lemma contiguous_block : forall a m rest,
  contiguous rest -> ~ In (ELocal a) rest -> contiguous (repeat (ELocal a) m ++ rest).
Proof.
  intros a m rest Hc Hn. induction m as [| m IH]; simpl; [exact Hc |].
  apply contiguous_cons; [exact IH |]. intros a' Ha Hin. injection Ha as <-.
  destruct m as [| m]; simpl in *; [contradiction | reflexivity].
Qed.

Lemma not_in_block : forall a b m rest,
  a <> b -> ~ In (ELocal a) rest -> ~ In (ELocal a) (repeat (ELocal b) m ++ rest).
Proof.
  intros a b m rest Hab Hn Hin. apply in_app_or in Hin as [Hin | Hin]; [| exact (Hn Hin)].
  apply repeat_spec in Hin. injection Hin as ->. exact (Hab eq_refl).
Qed.

(* ================================================================= *)
(** * 3. The Example *)
(* ================================================================= *)

Open Scope Z_scope.

Definition cx_f : ncb := {|
  n_label := "f"; n_params := ["k"]; n_inputs := []; n_locals := [];
  n_body := "arr" <[ 0 ]> ::= "arr" !! 0 - "k" |}.

Definition cx_g : ncb := {|
  n_label := "g"; n_params := []; n_inputs := []; n_locals := [];
  n_body := IF "arr" !! 0 > 0 THEN "x" ::= 1 ELSE SKIP END |}.

Definition G_cx := globals ["arr"; "x"].

(** The entry  g, f⟨k⟩ : 0 < k && k < arr[0]  (g first, as DepElim
    evaluates it with the waiting job's state first). *)
Definition φ_cx : cond := (0 < Gp "k" /\ Gp "k" < "arr" !! 0)%cond.

Theorem cx_entry : valid_entry G_cx φ_cx cx_g cx_f.
Proof. solve_entry. Qed.

Close Scope Z_scope.

Definition f_task : task_id := 1%nat.
Definition g_task : task_id := 2%nat.

(** [dep]: whether the dependence analysis relates two jobs; [true] is
    the sound answer here. *)
Definition spec_cx (dep : bool) : sched_spec := {|
  sp_cond := fun t t' => if Nat.eqb t g_task && Nat.eqb t' f_task then Some φ_cx else None;
  sp_dep := fun _ _ => dep; sp_later := fun _ => [] |}.

Definition job_f (jid : job_id) : job := {|
  j_jid := jid; j_tid := f_task; j_frame := frame cx_f;
  j_lstate := ("k" !-> 3%Z ; empty_state); j_body := ncb_cmd cx_f |}.

Definition job_g : job := {|
  j_jid := 2; j_tid := g_task; j_frame := frame cx_g;
  j_lstate := empty_state; j_body := ncb_cmd cx_g |}.

Definition s0 : state := (LElem "arr" 0%Z !-> 5%Z ; empty_state).

(** f1 (job 0) and f2 (job 1) in program order, then g (job 2).  f2
    waits for f1 (both write arr[0]); g waits for both (commutative
    dependences). *)
Definition cfg0 : config := {|
  c_running := [];
  c_waiting := [(job_f 0, empty_wset);
                (job_f 1, {| ws_jobs := [0%nat]; ws_tasks := [] |});
                (job_g,   {| ws_jobs := [0%nat; 1%nat]; ws_tasks := [] |})];
  c_gstate := s0; c_tasks := []; c_next := 3; c_over := fun _ => [] |}.

Lemma cfg0_fresh : ids_fresh cfg0.
Proof.
  split; simpl.
  - repeat constructor; simpl; intuition discriminate.
  - intros j Hj. repeat (destruct Hj as [<- | Hj]; [simpl; lia |]). contradiction.
Qed.

Lemma loop_free_run : forall c s, loop_free c = true -> ⟨ c , s ⟩ ↝* ⟨ SKIP , exec c s ⟩.
Proof. intros. apply exec_correct. assumption. Qed.

Lemma term_one : forall spec j jw g T n ov e,
  j_body j = SKIP -> e = ETerm (j_jid j) ->
  config_step spec {| c_running := [] ++ [j]; c_waiting := jw; c_gstate := g;
                      c_tasks := T; c_next := n; c_over := ov |}
    e {| c_running := []; c_waiting := jw; c_gstate := g; c_tasks := T; c_next := n;
         c_over := ov |}.
Proof. intros. subst. apply (SC_Terminate spec [] j []). assumption. Qed.

Ltac no_local :=
  let H := fresh in intro H;
  repeat match type of H with
  | In _ (_ ++ _) => apply in_app_or in H; destruct H as [H | H]
  | In _ (repeat _ _) => apply repeat_spec in H; discriminate H
  | In _ (_ :: _) => destruct H as [H | H]; [discriminate H |]
  | In _ [] => contradiction
  end.

(** With an unsound dependence analysis (f1, f2 reported independent),
    the execution g; f1; f2 is complete and serializable, and ends with
    x = 1. *)
Definition ov1 := upd_over (fun _ => []) 2 [0%nat].
Definition ov2 := upd_over ov1 2 [1%nat; 0%nat].
Definition ov3 := upd_over ov2 2 [].
Definition ov4 := upd_over ov3 0 [].
Definition ov5 := upd_over ov4 1 (ov4 1).

Ltac vacuous := apply still_ok_nil; vm_compute; reflexivity.

Theorem cx_execution : exists es cfg',
  complete_trace (spec_cx false) cfg0 es cfg' /\ contiguous es /\ c_gstate cfg' "x" = 1%Z.
Proof.
  (* g runs first, from s0; at its first step it re-checks both conditions *)
  set (sg := exec (ncb_cmd cx_g) (merge (frame cx_g) empty_state s0)).
  destruct (local_run (spec_cx false) _ _ _ _ (loop_free_run (ncb_cmd cx_g) _ eq_refl) eq_refl
              ltac:(discriminate)
              [] job_g [] [(job_f 0, empty_wset); (job_f 1, {| ws_jobs := [0%nat]; ws_tasks := [] |})]
              s0 [] 3 ov2 eq_refl eq_refl) as [m1 [l1 Tg]]; [| split; [intros x [] | right; intros x []] |].
  { split; [| right; split].
    - intros j2 Hj2 _. exists φ_cx. simpl in Hj2.
      destruct Hj2 as [<- | [<- | []]]; (split; [reflexivity | vm_compute; reflexivity]).
    - intros. left. split; reflexivity.
    - intros m wm _ Hm. simpl in Hm.
      destruct Hm as [Hm | [Hm | []]]; injection Hm as <- <-; reflexivity. }
  set (g1 := merge (frame cx_g) s0 sg) in Tg.
  set (sf1 := exec (ncb_cmd cx_f) (merge (frame cx_f) ("k" !-> 3%Z ; empty_state) g1)).
  destruct (local_run (spec_cx false) _ _ _ _ (loop_free_run (ncb_cmd cx_f) _ eq_refl) eq_refl
              ltac:(discriminate)
              [] (job_f 0) [] [(job_f 1, {| ws_jobs := [0%nat]; ws_tasks := [] |})]
              g1 [] 3 ov3 eq_refl eq_refl) as [m2 [l2 Tf1]]; [vacuous | split; [intros x [] | right; intros x []] |].
  set (g2 := merge (frame cx_f) g1 sf1) in Tf1.
  set (sf2 := exec (ncb_cmd cx_f) (merge (frame cx_f) ("k" !-> 3%Z ; empty_state) g2)).
  destruct (local_run (spec_cx false) _ _ _ _ (loop_free_run (ncb_cmd cx_f) _ eq_refl) eq_refl
              ltac:(discriminate)
              [] (job_f 1) [] [] g2 [] 3 ov5 eq_refl eq_refl) as [m3 [l3 Tf2]]; [vacuous | split; [intros x [] | right; intros x []] |].
  set (g3 := merge (frame cx_f) g2 sf2) in Tf2.
  set (es := [EDepElim 2 0; EDepElim 2 1; EFinish 2] ++ repeat (ELocal 2) m1 ++
             [ETerm 2; EFinish 0] ++ repeat (ELocal 0) m2 ++
             [ETerm 0; EDepElim 1 0; EFinish 1] ++ repeat (ELocal 1) m3 ++ [ETerm 1]).
  exists es, {| c_running := []; c_waiting := []; c_gstate := g3; c_tasks := []; c_next := 3;
                c_over := upd_over ov5 1 [] |}.
  split; [split |]; [| split; reflexivity | split].
  - unfold es. simpl app.
    (* g overtakes f1 and f2, while neither has started *)
    eapply TR_Step.
    { apply (SC_DepElim (spec_cx false) [] [(job_f 0, empty_wset); (job_f 1, {| ws_jobs := [0%nat]; ws_tasks := [] |})]
               job_g _ [] 0 s0 [] 3 (fun _ => []) [0%nat]); [simpl; auto |].
      right. exists (job_f 0), φ_cx.
      split; [simpl; tauto | split; [reflexivity | split; [reflexivity | split; [vm_compute; reflexivity | reflexivity]]]]. }
    eapply TR_Step.
    { apply (SC_DepElim (spec_cx false) [] [(job_f 0, empty_wset); (job_f 1, {| ws_jobs := [0%nat]; ws_tasks := [] |})]
               job_g _ [] 1 s0 [] 3 ov1 [1%nat; 0%nat]); [simpl; auto |].
      right. exists (job_f 1), φ_cx.
      split; [simpl; tauto | split; [reflexivity | split; [reflexivity | split; [vm_compute; reflexivity | reflexivity]]]]. }
    eapply TR_Step; [apply (SC_FinishWait (spec_cx false) [] [(job_f 0, empty_wset); (job_f 1, {| ws_jobs := [0%nat]; ws_tasks := [] |})] job_g [] s0 [] 3 ov2) |].
    apply (trace_app _ _ _ _ _ _ Tg).
    eapply TR_Step; [apply term_one; reflexivity |].
    eapply TR_Step; [apply (SC_FinishWait (spec_cx false) [] [] (job_f 0) [(job_f 1, {| ws_jobs := [0%nat]; ws_tasks := [] |})] g1 [] 3 ov3) |].
    apply (trace_app _ _ _ _ _ _ Tf1).
    eapply TR_Step; [apply term_one; reflexivity |].
    (* f2 drops f1, which has terminated *)
    eapply TR_Step.
    { apply (SC_DepElim (spec_cx false) [] [] (job_f 1) {| ws_jobs := [0%nat]; ws_tasks := [] |} [] 0 g2 [] 3 ov4 (ov4 1));
        [simpl; auto | left; split; reflexivity]. }
    eapply TR_Step; [apply (SC_FinishWait (spec_cx false) [] [] (job_f 1) [] g2 [] 3 ov5) |].
    apply (trace_app _ _ _ _ _ _ Tf2).
    eapply TR_Step; [apply term_one; reflexivity |].
    apply TR_Refl.
  - unfold es.
    repeat (apply contiguous_other; [| intros ? ?; discriminate]).
    apply contiguous_block; [| no_local].
    repeat (apply contiguous_other; [| intros ? ?; discriminate]).
    apply contiguous_block; [| no_local].
    repeat (apply contiguous_other; [| intros ? ?; discriminate]).
    apply contiguous_block; [| no_local].
    repeat (apply contiguous_other; [| intros ? ?; discriminate]).
    apply contiguous_nil.
  - vm_compute. reflexivity.
Qed.

(** Program order f1; f2; g ends with x = 0. *)
Theorem cx_program_order : forall s,
  runs_seq [job_f 0; job_f 1; job_g] s0 s -> s "x" = 0%Z.
Proof.
  intros s H.
  inversion H as [| ? ? ? s1 ? R1 H1]; subst.
  inversion H1 as [| ? ? ? s2 ? R2 H2]; subst.
  inversion H2 as [| ? ? ? s3 ? R3 H3]; subst.
  inversion H3; subst.
  simpl in R1, R2, R3.
  apply run_loop_free in R1; [| reflexivity].
  apply run_loop_free in R2; [| reflexivity].
  apply run_loop_free in R3; [| reflexivity].
  subst. vm_compute. reflexivity.
Qed.

(** Running g before f1 and f2 ends with x = 1. *)
Theorem cx_overtaken : forall s,
  runs_seq [job_g; job_f 0; job_f 1] s0 s -> s "x" = 1%Z.
Proof.
  intros s H.
  inversion H as [| ? ? ? s1 ? R1 H1]; subst.
  inversion H1 as [| ? ? ? s2 ? R2 H2]; subst.
  inversion H2 as [| ? ? ? s3 ? R3 H3]; subst.
  inversion H3; subst.
  simpl in R1, R2, R3.
  apply run_loop_free in R1; [| reflexivity].
  apply run_loop_free in R2; [| reflexivity].
  apply run_loop_free in R3; [| reflexivity].
  subst. vm_compute. reflexivity.
Qed.

(** Under the sound dependence analysis, f1 and f2 are not unordered ... *)
Theorem cx_blocked : forall s, ~ unordered (spec_cx true) s (job_f 0) (job_f 1).
Proof. intros s [[H _] | [φ12 [φ21 [H _]]]]; simpl in H; discriminate. Qed.

(** ... so, having overtaken both, g fails the re-check at its first step:
    its condition reads arr[0], and the closure is not pairwise unordered. *)
Theorem cx_blocked_recheck : forall s,
  ~ still_ok (spec_cx true) s job_g
      ([] ++ [] ++ map fst [(job_f 0, empty_wset); (job_f 1, {| ws_jobs := [0%nat]; ws_tasks := [] |})])
      [(job_f 0, empty_wset); (job_f 1, {| ws_jobs := [0%nat]; ws_tasks := [] |})] ov2.
Proof.
  intros s [_ [Fix | [H _]]].
  - destruct (Fix (job_f 0) ltac:(simpl; tauto) ltac:(vm_compute; tauto)) as [φ [Hφ Hn]].
    vm_compute in Hφ. injection Hφ as <-. vm_compute in Hn. discriminate.
  - apply (cx_blocked s). apply H.
    + apply cl_over; [simpl; tauto | vm_compute; tauto].
    + apply cl_over; [simpl; tauto | vm_compute; tauto].
    + discriminate.
Qed.

(** Summary: a sound entry whose condition holds for both f1 and f2, a
    final state of g; f1; f2 that program order does not produce, and the
    rule that excludes it. *)
Theorem overtaking_two_jobs :
  valid_entry G_cx φ_cx cx_g cx_f /\
  cond_eval s0 (j_lstate job_g) (j_lstate (job_f 0)) φ_cx = true /\
  cond_eval s0 (j_lstate job_g) (j_lstate (job_f 1)) φ_cx = true /\
  (forall s, runs_seq [job_g; job_f 0; job_f 1] s0 s -> s "x" = 1%Z) /\
  (forall s, runs_seq [job_f 0; job_f 1; job_g] s0 s -> s "x" = 0%Z) /\
  (forall s, ~ unordered (spec_cx true) s (job_f 0) (job_f 1)).
Proof.
  split; [exact cx_entry |]. split; [reflexivity |]. split; [reflexivity |].
  split; [exact cx_overtaken |]. split; [exact cx_program_order | exact cx_blocked].
Qed.

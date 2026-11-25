(** Correctness.v — Stage 5 of 5: Correctness of the Execution Model

    The proof outline (Apx. correctness-proof) has three parts:

    Part A (Faithfulness, JobGen.v [faithful]): inlining the job-generating
      program gives back the original program.  Proved.

    Part B (Linearization, Linearization.v [linearization]): a complete
      serializable execution equals running its jobs one at a time in some
      order.  Proved; serializability ([contiguous]) is the paper's
      assumption that lock synthesis admits only serializable interleavings.

    Part C (Canonicalization): that order can be taken to be program
      order (ProgramOrder.v [program_order_ncb]).  Under (S+), (D+) and
      (P), a complete execution is a pre-order run of its initial job,
      recording what each job spawns (SpawnExec.v [trace_pre_run]), and so
      ends where the sequential run of the job-generating program does
      ([exec_dfs_sp]), which ends where the original program does, outside
      the NCB-local variables (Inline.v [dfs_sim], with Part A).  Proved,
      under the assumptions listed at [main_theorem].

    Interleave.v replaces serializability by [over_atomic]: a job and a
    job it overtook do not run alongside each other; any other jobs may
    interleave ([main_theorem_interleave]).  [main_theorem_sync] assumes
    only that the execution is equivalent to one satisfying [over_atomic]
    ([sync_equiv]), as two-phase locking or optimistic concurrency
    control provides.

    This file states the whole as [main_theorem], Part C up to program
    order as [program_order_main], Part B as [serializable], and
    instantiates the swap step for the running example.
    [main_theorem_same_jobs] is the earlier form, which assumed [same_jobs]. *)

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
Require Import JobGen.
Require Import Sequential.
Require Import Inline.
Require Import Footprint.
Require Import Spawns.
Require Import SpawnOrder.
Require Import SpawnExec.
Require Import WaitsComplete.
Require Import Spawners.
Require Import Interleave.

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
Theorem program_order_main :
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
(** * 1b. Main Theorem: Executions End Where the Program Does *)
(* ================================================================= *)

(** The sequential run of the job-generating program of [c] ends where
    the original program [erase c] does, outside the NCB-local variables
    [X] (Part A, and (A2)). *)
Lemma sequential_sim :
  forall (c : tcmd) (preds : vertex -> list task_id) (locals : vertex -> list var) (X : list var),
  NoDup (0%nat :: map fst (snd (build c))) ->
  body_ok X (fst (build c)) ->
  (forall w b, In (w, b) (snd (build c)) -> body_ok X b) ->
  (forall w, incl (locals w) X) ->
  forall cfg j0 gs kids,
  c_tasks cfg = to_tasks preds locals c ->
  j_body j0 = fst (build c) -> j_frame j0 = [] ->
  dfs (c_tasks cfg) j0 (c_gstate cfg) gs kids ->
  exists σ, ⟨ erase c , c_gstate cfg ⟩ ↝* ⟨ SKIP , σ ⟩ /\ agree X gs σ.
Proof.
  intros c preds locals X Hnd Hok0 Hok Hlocx cfg j0 gs kids HT Hb0 Hf0 Hdfs.
  set (Ts := snd (build c)).
  assert (HndTs : NoDup (map fst Ts)) by (inversion Hnd; assumption).
  assert (H0 : ~ In 0%nat (map fst Ts)) by (inversion Hnd; assumption).
  destruct (build_args_ro c HndTs) as [Nj0 NjT].
  (* the sequential run is the original program *)
  rewrite HT in Hdfs.
  assert (Hfind : forall w t b, find_task (to_tasks preds locals c) w = Some t ->
                  lookup Ts w = Some b -> t_body t = b).
  { intros w t b Hft Hl. unfold to_tasks in Hft. rewrite find_map_tasks in Hft. simpl in Hft.
    destruct w as [| w'].
    - exfalso. apply H0. eapply lookup_some_In. exact Hl.
    - fold Ts in Hft. rewrite Hl in Hft. injection Hft as <-. reflexivity. }
  assert (Hcode : forall w t, find_task (to_tasks preds locals c) w = Some t -> code_ok Ts X (t_body t)).
  { intros w t Hft. unfold to_tasks in Hft. rewrite find_map_tasks in Hft. simpl in Hft.
    destruct w as [| w'].
    - injection Hft as <-. simpl.
      destruct Hok0 as [[Hn Hx] | [Hn Hi]]; [left; repeat split; assumption | right; split; assumption].
    - fold Ts in Hft. destruct (lookup Ts (S w')) as [b |] eqn:Hl; [| discriminate].
      injection Hft as <-. simpl. apply lookup_pair_In in Hl.
      destruct (Hok _ _ Hl) as [[Hn Hx] | [Hn Hi]];
        [left; repeat split; try assumption; exact (NjT _ _ Hl) | right; split; assumption]. }
  assert (Hloc : forall w t, find_task (to_tasks preds locals c) w = Some t -> incl (t_locals t) X).
  { intros w t Hft. unfold to_tasks in Hft. rewrite find_map_tasks in Hft. simpl in Hft.
    destruct w as [| w'];
      [injection Hft as <-; apply Hlocx |].
    destruct (lookup (snd (build c)) (S w')); [injection Hft as <-; apply Hlocx | discriminate]. }
  apply (dfs_sim _ Ts X Hfind Hcode Hloc _ _ _ _ Hdfs).
  split; [rewrite Hb0; apply faithful; exact HndTs |].
  split; [intros l _; reflexivity |].
  split; [rewrite Hb0; destruct Hok0 as [[Hn Hx] | [Hn Hi]];
          [left; repeat split; assumption | right; split; assumption] |].
  rewrite Hf0. intros l [].
Qed.

(** The earlier form of [main_theorem], under (S) and [same_jobs] instead of
    (S+), (D+) and (P), with (A1) in its semantic form: [dfs] asks
    [swap_ok] at each newJob. *)
Theorem main_theorem_same_jobs :
  forall (c : tcmd) (preds : vertex -> list task_id) (locals : vertex -> list var)
         (spec : sched_spec) (before : job -> job -> Prop) (G : is_global)
         (nb : task_id -> ncb) (X : list var),
  (forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' -> before a b -> before a' b') ->
  (forall a a' b b', same a a' -> same b b' -> sp_dep spec a b = sp_dep spec a' b') ->
  (forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t')) ->
  (forall tx ta tb φax φbx φba,
     sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx ->
     sp_cond spec tb ta = Some φba -> stable3 (nb tx) (nb ta) (nb tb) φax φbx φba) ->
  NoDup (0%nat :: map fst (snd (build c))) ->
  body_ok X (fst (build c)) ->
  (forall w b, In (w, b) (snd (build c)) -> body_ok X b) ->
  (forall w, incl (locals w) X) ->
  forall cfg es cfg' B j0 gs kids,
  c_tasks cfg = to_tasks preds locals c ->
  j_body j0 = fst (build c) -> j_frame j0 = [] ->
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
  exists σ, ⟨ erase c , c_gstate cfg ⟩ ↝* ⟨ SKIP , σ ⟩ /\ agree X (c_gstate cfg') σ.
Proof.
  intros c preds locals spec before G nb X Hbj Hds Hvalid Hstable Hnd Hok0 Hok Hlocx
    cfg es cfg' B j0 gs kids HT Hb0 Hf0 Htr Hterm Hcont Hfresh HB Hwc U Hncb Hci Hpi Htot Hdfs
    can Hp Hs Hsame.
  rewrite (dfs_program_order spec before Hbj Hds G nb Hvalid Hstable cfg es cfg' B j0 gs kids
             Htr Hterm Hcont Hfresh HB Hwc Hncb Hci Hpi Htot Hdfs can Hp Hs Hsame).
  exact (sequential_sim c preds locals X Hnd Hok0 Hok Hlocx cfg j0 gs kids HT Hb0 Hf0 Hdfs).
Qed.

(** Every complete serializable execution of the job-generating program of
    [c], from a single initial job, ends in a shared state that agrees,
    outside the NCB-local variables [X], with the state in which the
    original program [erase c] ends.

    Assumptions, as listed in the paper:
    - (V) every specification entry is valid and the entries are stable
      ([Hvalid], [Hstable]): the static checks;
    - (D) the dependence analysis is sound: the wait sets are complete
      ([waits_complete]), and of two independent jobs neither writes a
      shared name that the other mentions, the guards and arguments of
      its newJobs included ([disjoint_fp]), or that a condition between
      the other and some job reads ([cond_disj], together [fp_indep];
      [main_theorem_static] takes instead the decidable check
      [tdep_ok] on tasks); so they commute on
      the shared state and on what they spawn ((D+), [comm_sp_fp]), and
      do not change each other's conditions ([cond_pres_fp]);
    - (S+) the execution is serializable: the actions (local steps and
      forks) of each job are contiguous ([contiguous_f]);
    - (P) program order is the pre-order of the execution's fork tree
      ([preorder]), and it is strict;
    - (T) each job terminates when run alone, and so does the sequential
      run ([dfs_free]);
    - (A1) after its first newJob, a task reads nothing that a task it
      can spawn writes, and writes nothing that such a task reads or
      writes, outside that task's frame ([spawn_ok_all], Footprint.v);
    - (A2) code outside NCBs does not touch X and contains no inline NCB,
      and NCB bodies do not depend on the initial values of X ([body_ok],
      [locals]); the vertex ids are distinct ([NoDup]).
    The execution starts from the program's job alone, which has overtaken
    nothing.  [B] records each job at its first action ([blk_f]). *)
Theorem main_theorem :
  forall (c : tcmd) (preds : vertex -> list task_id) (locals : vertex -> list var)
         (spec : sched_spec) (before : job -> job -> Prop) (G : is_global)
         (nb : task_id -> ncb) (X : list var),
  (forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' -> before a b -> before a' b') ->
  (forall a, ~ before a a) ->
  (forall a a' b b', same a a' -> same b b' -> sp_dep spec a b = sp_dep spec a' b') ->
  (forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t')) ->
  (forall tx ta tb φax φbx φba,
     sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx ->
     sp_cond spec tb ta = Some φba -> stable3 (nb tx) (nb ta) (nb tb) φax φbx φba) ->
  NoDup (0%nat :: map fst (snd (build c))) ->
  body_ok X (fst (build c)) ->
  (forall w b, In (w, b) (snd (build c)) -> body_ok X b) ->
  (forall w, incl (locals w) X) ->
  forall cfg es cfg' B j0 gs kids,
  c_tasks cfg = to_tasks preds locals c ->
  j_body j0 = fst (build c) -> j_frame j0 = [] ->
  c_running cfg = [j0] -> c_waiting cfg = [] -> c_over cfg (j_jid j0) = [] ->
  trace spec cfg es cfg' -> terminal cfg' -> contiguous_f es -> ids_fresh cfg ->
  blk_f spec [] cfg es cfg' B -> waits_complete spec before B ->
  let U := trace_jobs cfg es in
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  fp_indep spec U ->
  (forall j g, In j U -> exists g' K, runs_sp (c_tasks cfg) [j] g g' K) ->
  (forall L, preorder (forks_of es) j0 L -> StronglySorted before L) ->
  spawn_ok_all (c_tasks cfg) 0%nat ->
  dfs_free (c_tasks cfg) j0 (c_gstate cfg) gs kids ->
  exists σ, ⟨ erase c , c_gstate cfg ⟩ ↝* ⟨ SKIP , σ ⟩ /\ agree X (c_gstate cfg') σ.
Proof.
  intros c preds locals spec before G nb X Hbj Hirr Hds Hvalid Hstable Hnd Hok0 Hok Hlocx
    cfg es cfg' B j0 gs kids HT Hb0 Hf0 Hr Hw Ho Htr Hterm Hcont Hfresh HB Hwc U Hncb Hcomm Htot
    Hpre Hsp Hdff.
  assert (Hroot : find_task (c_tasks cfg) 0%nat =
                  Some {| t_id := 0%nat; t_body := fst (build c); t_preds := preds 0%nat;
                          t_locals := locals 0%nat |})
    by (rewrite HT; unfold to_tasks; rewrite find_map_tasks; reflexivity).
  pose proof (of_task_root _ _ _ j0 Hroot Hb0) as Hot.
  (* the execution ends where the sequential run does *)
  rewrite (exec_dfs_sp spec before Hbj Hds Hirr G nb Hvalid Hstable cfg es cfg' B j0 gs kids
             Hr Hw Ho Htr Hterm Hcont Hfresh HB Hwc Hncb
             (fp_comm_trace spec cfg es cfg' Htr Hfresh (fun a b Ha Hb Hi => proj1 (Hcomm a b Ha Hb Hi)))
             (fp_cond_trace spec U Hcomm) Htot Hpre 0%nat Hot Hsp Hdff).
  (* (A1) from the syntactic condition; the sequential run is the original program *)
  destruct (dfs_free_dfs _ _ _ _ _ Hdff 0%nat Hot Hsp) as [Hdfs _].
  exact (sequential_sim c preds locals X Hnd Hok0 Hok Hlocx cfg j0 gs kids HT Hb0 Hf0 Hdfs).
Qed.

(** Program order is the pre-order of the execution's fork tree, and the
    wait sets are complete ([waits_complete_po], WaitsComplete.v) given
    two facts about the dependence analysis, for that order: (H1) a
    related job that precedes y is an ancestor of y, or its task is a
    predecessor of y's task, waited on at the spawn ([t_preds]) or with
    WaitNewTask ([sp_later]); (H2) a related job of a predecessor waited
    on only at the spawn, that precedes a forked job k, is created before
    k (the implementation's [order_spawners]). *)
Theorem main_theorem_po :
  forall (c : tcmd) (preds : vertex -> list task_id) (locals : vertex -> list var)
         (spec : sched_spec) (G : is_global) (nb : task_id -> ncb) (X : list var),
  (forall a a' b b', same a a' -> same b b' -> sp_dep spec a b = sp_dep spec a' b') ->
  (forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t')) ->
  (forall tx ta tb φax φbx φba,
     sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx ->
     sp_cond spec tb ta = Some φba -> stable3 (nb tx) (nb ta) (nb tb) φax φbx φba) ->
  NoDup (0%nat :: map fst (snd (build c))) ->
  body_ok X (fst (build c)) ->
  (forall w b, In (w, b) (snd (build c)) -> body_ok X b) ->
  (forall w, incl (locals w) X) ->
  forall cfg es cfg' B j0 gs kids,
  c_tasks cfg = to_tasks preds locals c ->
  j_body j0 = fst (build c) -> j_frame j0 = [] ->
  c_running cfg = [j0] -> c_waiting cfg = [] -> c_over cfg (j_jid j0) = [] ->
  trace spec cfg es cfg' -> terminal cfg' -> contiguous_f es -> ids_fresh cfg ->
  blk_f spec [] cfg es cfg' B ->
  let U := trace_jobs cfg es in
  (forall L, preorder (forks_of es) j0 L ->
     (forall a y ty, In a U -> In y U -> po L a y -> WaitsComplete.rel spec a y ->
        find_task (c_tasks cfg) (j_tid y) = Some ty ->
        reach (forks_of es) a y \/ In (j_tid a) (t_preds ty) \/ In (j_tid a) (sp_later spec (j_tid y))) /\
     (forall a k tk, In a U -> In k (forked es) -> po L a k -> WaitsComplete.rel spec a k ->
        find_task (c_tasks cfg) (j_tid k) = Some tk -> In (j_tid a) (t_preds tk) ->
        ~ In (j_tid a) (sp_later spec (j_tid k)) -> (j_jid a < j_jid k)%nat)) ->
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  fp_indep spec U ->
  (forall j g, In j U -> exists g' K, runs_sp (c_tasks cfg) [j] g g' K) ->
  spawn_ok_all (c_tasks cfg) 0%nat ->
  dfs_free (c_tasks cfg) j0 (c_gstate cfg) gs kids ->
  exists σ, ⟨ erase c , c_gstate cfg ⟩ ↝* ⟨ SKIP , σ ⟩ /\ agree X (c_gstate cfg') σ.
Proof.
  intros c preds locals spec G nb X Hds Hvalid Hstable Hnd Hok0 Hok Hlocx
    cfg es cfg' B j0 gs kids HT Hb0 Hf0 Hr Hw Ho Htr Hterm Hcont Hfresh HB U Hord Hncb Hcomm Htot Hsp Hdff.
  destruct (forks_bounds spec cfg es cfg' Htr Hfresh) as [Hb1 _].
  destruct (preorder_exists (forks_of es) (c_next cfg')
              (fun p c H => let '(conj a (conj _ b)) := Hb1 p c H in conj a b) j0) as [L HL].
  destruct (Hord L HL) as [Hp Hc].
  assert (Hall : all_jobs cfg = [j0]) by (unfold all_jobs; rewrite Hr, Hw; reflexivity).
  pose proof (L_nodup spec cfg cfg' es j0 L Htr Hfresh HL) as HndL.
  apply (main_theorem c preds locals spec (po L) G nb X (po_jid L) (fun a => po_irrefl L a HndL)
           Hds Hvalid Hstable Hnd Hok0 Hok Hlocx cfg es cfg' B j0 gs kids HT Hb0 Hf0 Hr Hw Ho
           Htr Hterm Hcont Hfresh HB (waits_complete_po spec cfg cfg' es j0 L Htr Hfresh Hall HL Hp Hc B HB)
           Hncb Hcomm Htot); [| exact Hsp | exact Hdff].
  intros L' HL'. rewrite (preorder_unique _ _ _ _ HL' HL). exact (po_sorted L HndL).
Qed.

(** As [main_theorem_po], with (H2) derived from the shape of the task
    graph ([spawners_ok], Spawners.v): spawning is acyclic, and each
    predecessor waited on at the spawn has the task's single spawner, along
    a chain of serial spawners; or is above the task along single spawners,
    with its own jobs created in program order; or is below it, while the
    root spawns the task once.  The implementation checks this
    ([Exe_pdg.spawners_ok]). *)
Theorem main_theorem_spawners :
  forall (c : tcmd) (preds : vertex -> list task_id) (locals : vertex -> list var)
         (spec : sched_spec) (G : is_global) (nb : task_id -> ncb) (X : list var),
  (forall a a' b b', same a a' -> same b b' -> sp_dep spec a b = sp_dep spec a' b') ->
  (forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t')) ->
  (forall tx ta tb φax φbx φba,
     sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx ->
     sp_cond spec tb ta = Some φba -> stable3 (nb tx) (nb ta) (nb tb) φax φbx φba) ->
  NoDup (0%nat :: map fst (snd (build c))) ->
  body_ok X (fst (build c)) ->
  (forall w b, In (w, b) (snd (build c)) -> body_ok X b) ->
  (forall w, incl (locals w) X) ->
  forall cfg es cfg' B j0 gs kids,
  c_tasks cfg = to_tasks preds locals c ->
  j_body j0 = fst (build c) -> j_frame j0 = [] ->
  c_running cfg = [j0] -> c_waiting cfg = [] -> c_over cfg (j_jid j0) = [] ->
  trace spec cfg es cfg' -> terminal cfg' -> contiguous_f es -> ids_fresh cfg ->
  blk_f spec [] cfg es cfg' B ->
  let U := trace_jobs cfg es in
  (forall L, preorder (forks_of es) j0 L ->
     forall a y ty, In a U -> In y U -> po L a y -> WaitsComplete.rel spec a y ->
       find_task (c_tasks cfg) (j_tid y) = Some ty ->
       reach (forks_of es) a y \/ In (j_tid a) (t_preds ty) \/ In (j_tid a) (sp_later spec (j_tid y))) ->
  (exists rk, spawners_ok spec (c_tasks cfg) j0 rk) ->
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  fp_indep spec U ->
  (forall j g, In j U -> exists g' K, runs_sp (c_tasks cfg) [j] g g' K) ->
  spawn_ok_all (c_tasks cfg) 0%nat ->
  dfs_free (c_tasks cfg) j0 (c_gstate cfg) gs kids ->
  exists σ, ⟨ erase c , c_gstate cfg ⟩ ↝* ⟨ SKIP , σ ⟩ /\ agree X (c_gstate cfg') σ.
Proof.
  intros c preds locals spec G nb X Hds Hvalid Hstable Hnd Hok0 Hok Hlocx
    cfg es cfg' B j0 gs kids HT Hb0 Hf0 Hr Hw Ho Htr Hterm Hcont Hfresh HB U Hpred [rk Hspw] Hncb Hcomm Htot Hsp Hdff.
  assert (Hall : all_jobs cfg = [j0]) by (unfold all_jobs; rewrite Hr, Hw; reflexivity).
  apply (main_theorem_po c preds locals spec G nb X Hds Hvalid Hstable Hnd Hok0 Hok Hlocx
           cfg es cfg' B j0 gs kids HT Hb0 Hf0 Hr Hw Ho Htr Hterm Hcont Hfresh HB);
    [| exact Hncb | exact Hcomm | exact Htot | exact Hsp | exact Hdff].
  intros L HL. split; [exact (Hpred L HL) |].
  intros a k tk Ha Hk Hpo _ Htk Hu Hl.
  exact (created_in_order spec cfg cfg' es j0 L Htr Hfresh Hall HL rk Hspw a k tk Ha Hk Hpo Htk Hu Hl).
Qed.

(** [main_theorem] with (S) replaced by [over_atomic] (Interleave.v): a
    job and a job it overtook do not run alongside each other.  A job
    that starts while another runs is then independent of it or its
    descendant (derived from the wait sets, [waits_running]), and (A1)
    ([spawn_ok_all]) keeps a descendant apart from what its ancestor runs
    after forking.  The re-check at a job's first step reads conditions
    that the other running jobs leave alone ([quiet], Jobs.v). *)
Theorem main_theorem_i :
  forall (c : tcmd) (preds : vertex -> list task_id) (locals : vertex -> list var)
         (spec : sched_spec) (before : job -> job -> Prop) (G : is_global)
         (nb : task_id -> ncb) (X : list var),
  (forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' -> before a b -> before a' b') ->
  (forall a, ~ before a a) ->
  (forall a a' b b', same a a' -> same b b' -> sp_dep spec a b = sp_dep spec a' b') ->
  (forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t')) ->
  (forall tx ta tb φax φbx φba,
     sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx ->
     sp_cond spec tb ta = Some φba -> stable3 (nb tx) (nb ta) (nb tb) φax φbx φba) ->
  NoDup (0%nat :: map fst (snd (build c))) ->
  body_ok X (fst (build c)) ->
  (forall w b, In (w, b) (snd (build c)) -> body_ok X b) ->
  (forall w, incl (locals w) X) ->
  forall cfg es cfg' B j0 gs kids,
  c_tasks cfg = to_tasks preds locals c ->
  j_body j0 = fst (build c) -> j_frame j0 = [] ->
  c_running cfg = [j0] -> c_waiting cfg = [] -> c_over cfg (j_jid j0) = [] ->
  trace spec cfg es cfg' -> terminal cfg' -> ids_fresh cfg ->
  blk_f spec [] cfg es cfg' B -> over_atomic es B -> waits_complete spec before B ->
  (forall pre p cp post, B = (pre ++ (p, cp) :: post)%list ->
     exists es', (exists pre', es = (pre' ++ es')%list /\ ~ acts (j_jid p) pre') /\ first_act es' = Some (j_jid p) /\
       forall a, In a (trace_jobs cfg es) -> ~ reach (forks_of es) a p -> acts (j_jid a) es' -> j_jid a <> j_jid p ->
         before a p -> WaitsComplete.rel spec a p -> W cp p a) ->
  let U := trace_jobs cfg es in
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  fp_indep spec U ->
  (forall j g, In j U -> exists g' K, runs_sp (c_tasks cfg) [j] g g' K) ->
  (forall L, preorder (forks_of es) j0 L -> StronglySorted before L) ->
  spawn_ok_all (c_tasks cfg) 0%nat ->
  dfs_free (c_tasks cfg) j0 (c_gstate cfg) gs kids ->
  exists σ, ⟨ erase c , c_gstate cfg ⟩ ↝* ⟨ SKIP , σ ⟩ /\ agree X (c_gstate cfg') σ.
Proof.
  intros c preds locals spec before G nb X Hbj Hirr Hds Hvalid Hstable Hnd Hok0 Hok Hlocx
    cfg es cfg' B j0 gs kids HT Hb0 Hf0 Hr Hw Ho Htr Hterm Hfresh HB Hatom Hwc Hwr U Hncb Hcomm Htot
    Hpre Hsp Hdff.
  assert (Hroot : find_task (c_tasks cfg) 0%nat =
                  Some {| t_id := 0%nat; t_body := fst (build c); t_preds := preds 0%nat;
                          t_locals := locals 0%nat |})
    by (rewrite HT; unfold to_tasks; rewrite find_map_tasks; reflexivity).
  pose proof (of_task_root _ _ _ j0 Hroot Hb0) as Hot.
  (* the execution ends where the sequential run does *)
  rewrite (exec_dfs_sp_i spec before Hbj Hds Hirr G nb Hvalid Hstable cfg es cfg' B j0 gs kids
             Hr Hw Ho Htr Hterm Hfresh HB Hwc Hatom Hwr Hncb (fun a b Ha Hb Hi => proj1 (Hcomm a b Ha Hb Hi))
             (fun x y Hx _ Hry Hne => anc_a1 spec cfg cfg' es j0 Htr Hfresh
                (ltac:(unfold all_jobs; rewrite Hr, Hw; reflexivity)) Hot Hsp x y Hx Hry Hne)
             (fp_comm_trace spec cfg es cfg' Htr Hfresh (fun a b Ha Hb Hi => proj1 (Hcomm a b Ha Hb Hi)))
             (fp_cond_trace spec U Hcomm) Htot Hpre 0%nat Hot Hsp Hdff).
  (* (A1) from the syntactic condition; the sequential run is the original program *)
  destruct (dfs_free_dfs _ _ _ _ _ Hdff 0%nat Hot Hsp) as [Hdfs _].
  exact (sequential_sim c preds locals X Hnd Hok0 Hok Hlocx cfg j0 gs kids HT Hb0 Hf0 Hdfs).
Qed.

(** [main_theorem_spawners] with (S) replaced by [over_atomic]. *)
Theorem main_theorem_interleave :
  forall (c : tcmd) (preds : vertex -> list task_id) (locals : vertex -> list var)
         (spec : sched_spec) (G : is_global) (nb : task_id -> ncb) (X : list var),
  (forall a a' b b', same a a' -> same b b' -> sp_dep spec a b = sp_dep spec a' b') ->
  (forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t')) ->
  (forall tx ta tb φax φbx φba,
     sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx ->
     sp_cond spec tb ta = Some φba -> stable3 (nb tx) (nb ta) (nb tb) φax φbx φba) ->
  NoDup (0%nat :: map fst (snd (build c))) ->
  body_ok X (fst (build c)) ->
  (forall w b, In (w, b) (snd (build c)) -> body_ok X b) ->
  (forall w, incl (locals w) X) ->
  forall cfg es cfg' B j0 gs kids,
  c_tasks cfg = to_tasks preds locals c ->
  j_body j0 = fst (build c) -> j_frame j0 = [] ->
  c_running cfg = [j0] -> c_waiting cfg = [] -> c_over cfg (j_jid j0) = [] ->
  trace spec cfg es cfg' -> terminal cfg' -> ids_fresh cfg ->
  blk_f spec [] cfg es cfg' B -> over_atomic es B ->
  let U := trace_jobs cfg es in
  (forall L, preorder (forks_of es) j0 L ->
     forall a y ty, In a U -> In y U -> po L a y -> WaitsComplete.rel spec a y ->
       find_task (c_tasks cfg) (j_tid y) = Some ty ->
       reach (forks_of es) a y \/ In (j_tid a) (t_preds ty) \/ In (j_tid a) (sp_later spec (j_tid y))) ->
  (exists rk, spawners_ok spec (c_tasks cfg) j0 rk) ->
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  fp_indep spec U ->
  (forall j g, In j U -> exists g' K, runs_sp (c_tasks cfg) [j] g g' K) ->
  spawn_ok_all (c_tasks cfg) 0%nat ->
  dfs_free (c_tasks cfg) j0 (c_gstate cfg) gs kids ->
  exists σ, ⟨ erase c , c_gstate cfg ⟩ ↝* ⟨ SKIP , σ ⟩ /\ agree X (c_gstate cfg') σ.
Proof.
  intros c preds locals spec G nb X Hds Hvalid Hstable Hnd Hok0 Hok Hlocx
    cfg es cfg' B j0 gs kids HT Hb0 Hf0 Hr Hw Ho Htr Hterm Hfresh HB Hil U Hpred [rk Hspw] Hncb Hcomm Htot Hsp Hdff.
  assert (Hall : all_jobs cfg = [j0]) by (unfold all_jobs; rewrite Hr, Hw; reflexivity).
  destruct (forks_bounds spec cfg es cfg' Htr Hfresh) as [Hb1 _].
  destruct (preorder_exists (forks_of es) (c_next cfg')
              (fun p c H => let '(conj a (conj _ b)) := Hb1 p c H in conj a b) j0) as [L HL].
  pose proof (L_nodup spec cfg cfg' es j0 L Htr Hfresh HL) as HndL.
  assert (Hc : forall a k tk, In a U -> In k (forked es) -> po L a k -> WaitsComplete.rel spec a k ->
                 find_task (c_tasks cfg) (j_tid k) = Some tk -> In (j_tid a) (t_preds tk) ->
                 ~ In (j_tid a) (sp_later spec (j_tid k)) -> (j_jid a < j_jid k)%nat).
  { intros a k tk Ha Hk Hpo _ Htk Hu Hl.
    exact (created_in_order spec cfg cfg' es j0 L Htr Hfresh Hall HL rk Hspw a k tk Ha Hk Hpo Htk Hu Hl). }
  apply (main_theorem_i c preds locals spec (po L) G nb X (po_jid L) (fun a => po_irrefl L a HndL)
           Hds Hvalid Hstable Hnd Hok0 Hok Hlocx cfg es cfg' B j0 gs kids HT Hb0 Hf0 Hr Hw Ho
           Htr Hterm Hfresh HB Hil
           (waits_complete_po spec cfg cfg' es j0 L Htr Hfresh Hall HL (Hpred L HL) Hc B HB)
           (waits_running spec cfg cfg' es j0 L Htr Hfresh Hall HL (Hpred L HL) Hc B HB)
           Hncb Hcomm Htot); [| exact Hsp | exact Hdff].
  intros L' HL'. rewrite (preorder_unique _ _ _ _ HL' HL). exact (po_sorted L HndL).
Qed.

(** (S) as the synchronization layer guarantees it: the execution need
    not itself satisfy [over_atomic], but it is equivalent to one that
    does, i.e. a protocol such as two-phase locking or optimistic
    concurrency control makes the steps of a job and a job it overtook
    equivalent to running one entirely before the other.  Equivalent
    means: an execution of the same program, from the same configuration,
    that forks the same jobs and ends in the same shared state. *)
Definition sync_equiv (spec : sched_spec) (cfg : config) (es : list event) (cfg' : config) : Prop :=
  exists es' cfg'' B', trace spec cfg es' cfg'' /\ terminal cfg'' /\ c_gstate cfg'' = c_gstate cfg' /\
    blk_f spec [] cfg es' cfg'' B' /\ over_atomic es' B' /\
    forked es' = forked es /\ forks_of es' = forks_of es.

(** [main_theorem_interleave] for executions that the synchronization
    layer makes equivalent to ones satisfying [over_atomic]. *)
Theorem main_theorem_sync :
  forall (c : tcmd) (preds : vertex -> list task_id) (locals : vertex -> list var)
         (spec : sched_spec) (G : is_global) (nb : task_id -> ncb) (X : list var),
  (forall a a' b b', same a a' -> same b b' -> sp_dep spec a b = sp_dep spec a' b') ->
  (forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t')) ->
  (forall tx ta tb φax φbx φba,
     sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx ->
     sp_cond spec tb ta = Some φba -> stable3 (nb tx) (nb ta) (nb tb) φax φbx φba) ->
  NoDup (0%nat :: map fst (snd (build c))) ->
  body_ok X (fst (build c)) ->
  (forall w b, In (w, b) (snd (build c)) -> body_ok X b) ->
  (forall w, incl (locals w) X) ->
  forall cfg es cfg' j0 gs kids,
  c_tasks cfg = to_tasks preds locals c ->
  j_body j0 = fst (build c) -> j_frame j0 = [] ->
  c_running cfg = [j0] -> c_waiting cfg = [] -> c_over cfg (j_jid j0) = [] ->
  ids_fresh cfg -> sync_equiv spec cfg es cfg' ->
  let U := trace_jobs cfg es in
  (forall L, preorder (forks_of es) j0 L ->
     forall a y ty, In a U -> In y U -> po L a y -> WaitsComplete.rel spec a y ->
       find_task (c_tasks cfg) (j_tid y) = Some ty ->
       reach (forks_of es) a y \/ In (j_tid a) (t_preds ty) \/ In (j_tid a) (sp_later spec (j_tid y))) ->
  (exists rk, spawners_ok spec (c_tasks cfg) j0 rk) ->
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  fp_indep spec U ->
  (forall j g, In j U -> exists g' K, runs_sp (c_tasks cfg) [j] g g' K) ->
  spawn_ok_all (c_tasks cfg) 0%nat ->
  dfs_free (c_tasks cfg) j0 (c_gstate cfg) gs kids ->
  exists σ, ⟨ erase c , c_gstate cfg ⟩ ↝* ⟨ SKIP , σ ⟩ /\ agree X (c_gstate cfg') σ.
Proof.
  intros c preds locals spec G nb X Hds Hvalid Hstable Hnd Hok0 Hok Hlocx
    cfg es cfg' j0 gs kids HT Hb0 Hf0 Hr Hw Ho Hfresh [es' [cfg'' [B' [Htr [Hterm [Eg [HB [Hil [Ef Efo]]]]]]]]]
    U Hpred Hspw Hncb Hcomm Htot Hsp Hdff.
  assert (EU : trace_jobs cfg es' = U) by (unfold U, trace_jobs; rewrite Ef; reflexivity).
  rewrite <- Eg.
  apply (main_theorem_interleave c preds locals spec G nb X Hds Hvalid Hstable Hnd Hok0 Hok Hlocx
           cfg es' cfg'' B' j0 gs kids HT Hb0 Hf0 Hr Hw Ho Htr Hterm Hfresh HB Hil);
    rewrite ?EU, ?Efo; assumption.
Qed.

(** The whole under the weakened (S), with (D) as the decidable check on
    tasks and the specification ([tdep_ok], as in [main_theorem_static]):
    what remains assumed about the dependence analysis is (H1) and that it
    relates every two jobs whose tasks fail the check. *)
Corollary main_theorem_checked :
  forall (c : tcmd) (preds : vertex -> list task_id) (locals : vertex -> list var)
         (spec : sched_spec) (G : is_global) (nb : task_id -> ncb) (X : list var),
  (forall a a' b b', same a a' -> same b b' -> sp_dep spec a b = sp_dep spec a' b') ->
  (forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t')) ->
  (forall tx ta tb φax φbx φba,
     sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx ->
     sp_cond spec tb ta = Some φba -> stable3 (nb tx) (nb ta) (nb tb) φax φbx φba) ->
  NoDup (0%nat :: map fst (snd (build c))) ->
  body_ok X (fst (build c)) ->
  (forall w b, In (w, b) (snd (build c)) -> body_ok X b) ->
  (forall w, incl (locals w) X) ->
  forall cfg es cfg' B j0 gs kids,
  c_tasks cfg = to_tasks preds locals c ->
  j_tid j0 = 0%nat -> j_body j0 = fst (build c) -> j_frame j0 = [] ->
  c_running cfg = [j0] -> c_waiting cfg = [] -> c_over cfg (j_jid j0) = [] ->
  trace spec cfg es cfg' -> terminal cfg' -> ids_fresh cfg ->
  blk_f spec [] cfg es cfg' B -> over_atomic es B ->
  let U := trace_jobs cfg es in
  (forall L, preorder (forks_of es) j0 L ->
     forall a y ty, In a U -> In y U -> po L a y -> WaitsComplete.rel spec a y ->
       find_task (c_tasks cfg) (j_tid y) = Some ty ->
       reach (forks_of es) a y \/ In (j_tid a) (t_preds ty) \/ In (j_tid a) (sp_later spec (j_tid y))) ->
  (exists rk, spawners_ok spec (c_tasks cfg) j0 rk) ->
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  (forall a b, indep_s spec a b -> tdep_ok (c_tasks cfg) spec (j_tid a) (j_tid b) = true) ->
  (forall j g, In j U -> exists g' K, runs_sp (c_tasks cfg) [j] g g' K) ->
  spawn_ok_all (c_tasks cfg) 0%nat ->
  dfs_free (c_tasks cfg) j0 (c_gstate cfg) gs kids ->
  exists σ, ⟨ erase c , c_gstate cfg ⟩ ↝* ⟨ SKIP , σ ⟩ /\ agree X (c_gstate cfg') σ.
Proof.
  intros c preds locals spec G nb X Hds Hvalid Hstable Hnd Hok0 Hok Hlocx
    cfg es cfg' B j0 gs kids HT Ht0 Hb0 Hf0 Hr Hw Ho Htr Hterm Hfresh HB Hil U Hpred Hspw Hncb Hck Htot Hsp Hdff.
  apply (main_theorem_interleave c preds locals spec G nb X Hds Hvalid Hstable Hnd Hok0 Hok Hlocx
           cfg es cfg' B j0 gs kids HT Hb0 Hf0 Hr Hw Ho Htr Hterm Hfresh HB Hil Hpred Hspw Hncb);
    try assumption.
  apply (tdep_fp_indep spec cfg es cfg' j0 Htr); [unfold all_jobs; rewrite Hr, Hw; reflexivity | | exact Hck].
  exists {| t_id := 0%nat; t_body := fst (build c); t_preds := preds 0%nat; t_locals := locals 0%nat |}.
  rewrite Ht0, HT. unfold to_tasks. rewrite find_map_tasks. simpl.
  split; [reflexivity | split; [exact Hb0 | rewrite Hf0; intros x []]].
Qed.

(** (D) as a decidable check on the tasks and the specification: the
    analysis declares two jobs independent only if their tasks pass
    [tdep_ok].  The initial job is the root task's. *)
Corollary main_theorem_static :
  forall (c : tcmd) (preds : vertex -> list task_id) (locals : vertex -> list var)
         (spec : sched_spec) (before : job -> job -> Prop) (G : is_global)
         (nb : task_id -> ncb) (X : list var),
  (forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' -> before a b -> before a' b') ->
  (forall a, ~ before a a) ->
  (forall a a' b b', same a a' -> same b b' -> sp_dep spec a b = sp_dep spec a' b') ->
  (forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t')) ->
  (forall tx ta tb φax φbx φba,
     sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx ->
     sp_cond spec tb ta = Some φba -> stable3 (nb tx) (nb ta) (nb tb) φax φbx φba) ->
  NoDup (0%nat :: map fst (snd (build c))) ->
  body_ok X (fst (build c)) ->
  (forall w b, In (w, b) (snd (build c)) -> body_ok X b) ->
  (forall w, incl (locals w) X) ->
  forall cfg es cfg' B j0 gs kids,
  c_tasks cfg = to_tasks preds locals c ->
  j_tid j0 = 0%nat -> j_body j0 = fst (build c) -> j_frame j0 = [] ->
  c_running cfg = [j0] -> c_waiting cfg = [] -> c_over cfg (j_jid j0) = [] ->
  trace spec cfg es cfg' -> terminal cfg' -> contiguous_f es -> ids_fresh cfg ->
  blk_f spec [] cfg es cfg' B -> waits_complete spec before B ->
  let U := trace_jobs cfg es in
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  (forall a b, indep_s spec a b -> tdep_ok (c_tasks cfg) spec (j_tid a) (j_tid b) = true) ->
  (forall j g, In j U -> exists g' K, runs_sp (c_tasks cfg) [j] g g' K) ->
  (forall L, preorder (forks_of es) j0 L -> StronglySorted before L) ->
  spawn_ok_all (c_tasks cfg) 0%nat ->
  dfs_free (c_tasks cfg) j0 (c_gstate cfg) gs kids ->
  exists σ, ⟨ erase c , c_gstate cfg ⟩ ↝* ⟨ SKIP , σ ⟩ /\ agree X (c_gstate cfg') σ.
Proof.
  intros c preds locals spec before G nb X Hbj Hirr Hds Hvalid Hstable Hnd Hok0 Hok Hlocx
    cfg es cfg' B j0 gs kids HT Ht0 Hb0 Hf0 Hr Hw Ho Htr Hterm Hcont Hfresh HB Hwc U Hncb Hck Htot
    Hpre Hsp Hdff.
  apply (main_theorem c preds locals spec before G nb X Hbj Hirr Hds Hvalid Hstable Hnd Hok0 Hok Hlocx
           cfg es cfg' B j0 gs kids HT Hb0 Hf0 Hr Hw Ho Htr Hterm Hcont Hfresh HB Hwc Hncb); try assumption.
  apply (tdep_fp_indep spec cfg es cfg' j0 Htr); [unfold all_jobs; rewrite Hr, Hw; reflexivity | | exact Hck].
  exists {| t_id := 0%nat; t_body := fst (build c); t_preds := preds 0%nat; t_locals := locals 0%nat |}.
  rewrite Ht0, HT. unfold to_tasks. rewrite find_map_tasks. simpl.
  split; [reflexivity | split; [exact Hb0 | rewrite Hf0; intros x []]].
Qed.

(* ================================================================= *)
(** * 1c. (A1) for the Running Example *)
(* ================================================================= *)

(** The tasks of Ex. motivation (JobGen.v, [mot_build]) satisfy the
    syntactic condition of (A1): Init spawns only the loop, the loop
    writes only i after spawning, and f and g get i by value and write
    only arr and out. *)
Example mot_spawn_ok : forall calc compute calc2 calc3 preds,
  spawn_ok_all (to_tasks preds mot_locals (mot_ast calc compute calc2 calc3)) 0%nat.
Proof. intros. apply (spawn_ok_allb_sound _ 4). reflexivity. Qed.

(** The specification of Ex. motivation on its tasks: f is task 2, g is
    task 3 ([mot_build]). *)
Definition mot_cond_fg : cond :=
  COr (CNot (CEq (CEVar (VF "i")) (CEVar (VG "i"))))
      (CAnd (CEq (CEVar (VF "i")) (CEVar (VG "i"))) (CLt (CENum 0) (CEArr "arr" (CEVar (VF "i"))))).
Definition mot_cond_ne : cond := CNot (CEq (CEVar (VF "i")) (CEVar (VG "i"))).

Definition mot_spec : sched_spec := {|
  sp_cond := fun u t =>
    match u, t with
    | 2, 3 | 3, 2 => Some mot_cond_fg
    | 2, 2 | 3, 3 => Some mot_cond_ne
    | _, _ => None
    end%nat;
  sp_dep := fun _ _ => true; sp_later := fun _ => [] |}.

(** The running example also satisfies (A1) for the conditions: after
    spawning, the loop writes only i, which no condition reads. *)
Example mot_spawn_cond_ok : forall calc compute calc2 calc3 preds,
  spawn_cond_ok_all mot_spec (to_tasks preds mot_locals (mot_ast calc compute calc2 calc3)) 0%nat.
Proof.
  intros. apply (spawn_cond_ok_allb_sound _ _ [2; 3]%nat 4).
  - intros u t φ H. simpl in H.
    destruct u as [| [| [| [| u]]]]; try discriminate; destruct t as [| [| [| [| t]]]]; try discriminate;
      simpl; auto.
  - reflexivity.
Qed.

(** A loop that writes, after spawning, an array that the condition of
    the jobs it spawns reads is rejected. *)
Example spawn_cond_ok_rejects :
  spawn_cond_ok_allb mot_spec
    [ {| t_id := 0%nat; t_body := CSeq (CNewJob 2%nat []) (CStore "arr" 0%Z 1%Z); t_preds := []; t_locals := [] |};
      {| t_id := 2%nat; t_body := CSkip; t_preds := []; t_locals := [] |} ] [2; 3]%nat 4 0%nat = false.
Proof. reflexivity. Qed.

(** A parent that writes, after spawning, a variable its child reads is
    rejected. *)
Example spawn_ok_rejects :
  spawn_ok_allb
    [ {| t_id := 0%nat; t_body := CSeq (CNewJob 1%nat []) (CAsgn "x" 1%Z); t_preds := []; t_locals := [] |};
      {| t_id := 1%nat; t_body := CAsgn "y" (AVar "x"); t_preds := []; t_locals := [] |} ] 4 0%nat = false.
Proof. reflexivity. Qed.

(** The check accepts two tasks that write different variables, and
    rejects them once one reads what the other writes, or once a
    condition of one reads what the other writes. *)
Example tdep_ok_accepts :
  let T := [ {| t_id := 1%nat; t_body := CAsgn "x" 1%Z; t_preds := []; t_locals := [] |};
             {| t_id := 2%nat; t_body := CAsgn "y" 2%Z; t_preds := []; t_locals := [] |} ] in
  tdep_ok T {| sp_cond := fun _ _ => None; sp_dep := fun _ _ => false; sp_later := fun _ => [] |} 1%nat 2%nat = true.
Proof. reflexivity. Qed.

Example tdep_ok_rejects :
  let T := [ {| t_id := 1%nat; t_body := CAsgn "x" 1%Z; t_preds := []; t_locals := [] |};
             {| t_id := 2%nat; t_body := CAsgn "y" (AVar "x"); t_preds := []; t_locals := [] |} ] in
  tdep_ok T {| sp_cond := fun _ _ => None; sp_dep := fun _ _ => false; sp_later := fun _ => [] |} 1%nat 2%nat = false.
Proof. reflexivity. Qed.

Example tdep_ok_rejects_cond :
  let T := [ {| t_id := 1%nat; t_body := CAsgn "x" 1%Z; t_preds := []; t_locals := [] |};
             {| t_id := 2%nat; t_body := CAsgn "y" 2%Z; t_preds := []; t_locals := [] |} ] in
  tdep_ok T {| sp_cond := fun u v => if andb (Nat.eqb u 2) (Nat.eqb v 2)
                                     then Some (CEq (CEVar (VGl "x")) (CENum 0)) else None;
               sp_dep := fun _ _ => false; sp_later := fun _ => [] |} 1%nat 2%nat = false.
Proof. reflexivity. Qed.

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
                     overtake a waiting or running job whose condition
                     holds; the job's first local step re-checks the
                     conditions in the current state and, unless each
                     reads only parameters, that the closure of the
                     overtaken jobs (what they still wait for or have
                     overtaken) is pairwise unordered.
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
                     the facts at each job's first step ([sort_correct]),
                     for any deterministic notion of run ([sort_correct_r]).
    ProgramOrder.v   Part C up to program order ([program_order],
                     [program_order_ncb]): a complete serializable
                     execution ends where running its jobs one at a time
                     in program order does.  Assumed: the wait sets are
                     complete ([waits_complete]); independent jobs commute
                     and do not change each other's conditions (soundness
                     of the dependence analysis); each job terminates.
                     Def. Valid and stability are the static checks.

    Sequential.v     the sequential run of the job-generating program
                     ([dfs]) is a run of whole jobs in pre-order
                     ([dfs_blocks]), if at each newJob the rest of the
                     parent commutes with the child's subtree (A1).
    Inline.v         the sequential run ends where the original program
                     does, outside the NCB-local variables X ([dfs_sim]),
                     if code outside NCBs does not touch X and NCB bodies
                     do not depend on the initial values of X (A2).
                     JobGen passes by value only variables the subtree does
                     not write ([build_args_ro]), so copies stay exact.
                     JobGen.v  It passes no variable that a task other
                     than the spawner and its ancestors writes, as the
                     implementation does ([sib_build]): such a copy,
                     taken at the fork, could precede that task's write.

    Footprint.v      (A1) from a syntactic condition ([spawn_ok_all]):
                     after its first newJob, a task reads nothing a task
                     it can spawn writes, and writes nothing such a task
                     reads or writes, outside that task's frame.  Then the
                     sequential run without the (A1) premise is a [dfs]
                     ([dfs_free_dfs]).  The condition is decidable
                     ([spawn_ok_allb_sound]); the running example meets it
                     ([mot_spawn_ok]).

    Spawns.v         runs that record the children each job spawns
                     ([run_body], [pre_run]); the sequential run is a
                     pre-order run ([dfs_pre_run]), which is unique
                     ([pre_run_unique]); Part B recording forks
                     ([linearization_sp]).
    SpawnOrder.v     the jobs, in the order of their first actions (local
                     step or fork), give the final state and the trace's
                     forks ([first_action_run]), and the facts the sorting
                     needs hold along that order ([first_action_facts]).
    SpawnExec.v      sorting into program order keeps what each job spawns
                     (Canonical.v is generic in the state), and under (P)
                     the sorted run is the pre-order run ([trace_pre_run],
                     [exec_dfs_sp]).  This replaces the assumption [same_jobs] of
                     [main_theorem_same_jobs] ([dfs_program_order]).
                     (D) from footprints ([comm_sp_fp], [cond_pres_fp]),
                     and the footprints from a decidable check on tasks
                     ([tdep_ok], [tdep_fp_indep]).
    WaitsComplete.v  the wait sets are complete for program order taken
                     as the pre-order of the fork tree ([waits_complete_po]),
                     if the analysis relates the tasks of related jobs
                     (H1) and a job of a predecessor waited on only at the
                     spawn is created first (H2).  A job created later
                     descends from a job that exists now and may spawn its
                     task ([created_by]), which WaitNewTask excludes.
                     [main_theorem_po] drops [before], its properties and
                     [waits_complete].
    Spawners.v       (H2) from the shape of the task graph
                     ([created_in_order]): the jobs of a serial task whose
                     own jobs are created in program order wait, at their
                     spawn, on the earlier ones until they are gone, so
                     the children of the earlier ones are created first
                     ([ord_of_cr], [cr_chain]).  [main_theorem_spawners]
                     replaces (H2) by [spawners_ok].
    Interleave.v     (S) replaced by [over_atomic]: a job and a job it
                     overtook do not run alongside each other (what lock
                     synthesis must provide).  A job that starts while
                     another runs is then independent of it or its
                     descendant: otherwise the wait sets
                     ([waits_running], [waits_complete]) make one
                     overtake the other.  Running the jobs one at a time
                     in first-action order still ends in the final state
                     ([interleave_inv]): each action moves left past the
                     runs of the jobs that started after its job, which
                     are disjoint from it, or are its descendants, which
                     (A1) keeps apart from the code it runs after forking
                     ([anc_a1], from [spawn_ok_all]).  The re-check facts
                     carry over: the state where a job runs in that order
                     is the state at its first action followed by what
                     the jobs it started within still do
                     ([complete_chain]), and the re-check requires those
                     running jobs to write nothing its conditions read
                     ([quiet], Jobs.v).  [main_theorem_interleave] is
                     [main_theorem_spawners] under [over_atomic];
                     contiguous traces satisfy it
                     ([contiguous_over_atomic]).  [main_theorem_sync]
                     needs only an equivalent execution that satisfies
                     it ([sync_equiv]).  [spawn_cond_ok_allb]
                     checks (A1) for conditions, which the theorem no
                     longer needs.

    (D+) is not assumed, nor is it that independent jobs do not change
    each other's conditions: [main_theorem] derives both from disjoint
    footprints ([comm_sp_fp], [cond_pres_fp]); [main_theorem_static]
    derives the footprints from a decidable check on tasks and the
    specification ([tdep_ok], [tdep_fp_indep]).  Assumed, not proved:
    that the tool's dependence analysis relates any two jobs whose tasks
    fail the check.  The implementation counts the shared variables
    of the conditions involving a named block as reads of that block
    (Exe_pdg.cond_read_ids).  Not covered by the JobGen rule: an ancestor
    that writes a variable after forking a task that writes it too.
    Not modeled: a job that writes a by-value copy
    (2d-array, psdswp pass q and the job mutates it); JobGen does not pass
    such variables, so these benchmarks fall outside the theorem. *)

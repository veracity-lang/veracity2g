(** SpawnExec.v -- Executions Are Pre-order Runs (Part 3 of trace_pre_run)

    SpawnOrder.v runs the jobs one at a time, in the order of their first
    actions, recording the children each spawns; the facts that the
    sorting proof needs hold along that order.  Here the sorting proof
    (Canonical.v) runs on states that also hold the children recorded so
    far for each parent ([aruns]), so sorting into program order keeps
    what each job spawns.  Under (P), program order is the pre-order of
    the fork tree, and the sorted run, with the jobs that have nothing to
    do put back, is the pre-order run from the initial job.  (D+) holds
    for jobs with disjoint footprints ([comm_sp_fp]). *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Sorting.Permutation.
From Stdlib Require Import Sorting.Sorted.
From Stdlib Require Import Lia.
From Stdlib Require Import Logic.FunctionalExtensionality.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Jobs.
Require Import Linearization.
Require Import Stability.
Require Import Overtake.
Require Import Canonical.
Require Import ProgramOrder.
Require Import Sequential.
Require Import Inline.
Require Import Footprint.
Require Import Spawns.
Require Import SpawnOrder.

Open Scope list_scope.

(* ================================================================= *)
(** * 1. Runs That Keep the Children of Each Parent *)
(* ================================================================= *)

Lemma recs_app : forall p K1 K2, recs p (K1 ++ K2) = recs p K1 ++ recs p K2.
Proof. intros. unfold recs. rewrite map_app, filter_app, map_app. reflexivity. Qed.

Lemma recs_none : forall p K, (forall x, In x K -> fst x <> p) -> recs p K = [].
Proof.
  intros p K H. induction K as [| x K IH]; [reflexivity |].
  unfold recs in *. simpl. destruct (Nat.eqb (fst x) p) eqn:E.
  - apply Nat.eqb_eq in E. exfalso. exact (H x (or_introl eq_refl) E).
  - apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma recs_tag : forall p cs, recs p (map (fun c => (p, c)) cs) = map fview cs.
Proof.
  intros p cs. induction cs as [| c cs IH]; [reflexivity |].
  unfold recs in *. simpl. rewrite Nat.eqb_refl. simpl. f_equal. exact IH.
Qed.

Lemma recs_cview : forall p K1 K2, map cview K1 = map cview K2 -> recs p K1 = recs p K2.
Proof. intros p K1 K2 H. unfold recs. rewrite H. reflexivity. Qed.

(** The children a trace records for [p] are those it forks. *)
Lemma recs_forks : forall p es, recs p (fork_pairs es) = map fview (forks_of es p).
Proof.
  intros p es. induction es as [| e es IH]; [reflexivity |].
  destruct e; simpl; try exact IH.
  unfold recs in *. simpl. destruct (Nat.eqb j p); simpl; [f_equal |]; exact IH.
Qed.

Section Aug.
Variable T : task_list.

Lemma runs_sp_det : forall l g g1 g2 K1 K2,
  runs_sp T l g g1 K1 -> runs_sp T l g g2 K2 -> g1 = g2 /\ K1 = K2.
Proof.
  intros l g g1 g2 K1 K2 H1. revert g2 K2.
  induction H1 as [g | j js g0 s' K g2' K' Rb Rs IH]; intros g2 K2 H2;
    inversion H2 as [| ? ? ? s'' Kb ? Kr Rb' Rs']; subst; [split; reflexivity |].
  destruct (run_body_det _ _ _ _ _ _ _ Rb Rb') as [<- <-].
  destruct (IH _ _ Rs') as [<- <-]. split; reflexivity.
Qed.

Lemma runs_sp_app_inv : forall l1 l2 g g2 K,
  runs_sp T (l1 ++ l2) g g2 K ->
  exists g1 K1 K2, runs_sp T l1 g g1 K1 /\ runs_sp T l2 g1 g2 K2 /\ K = K1 ++ K2.
Proof.
  induction l1 as [| j l1 IH]; intros l2 g g2 K H; simpl in H.
  - exists g, [], K. split; [constructor | split; [exact H | reflexivity]].
  - inversion H as [| ? ? ? s' Kb ? Kr Rb Rs]; subst.
    destruct (IH _ _ _ _ Rs) as [g1 [K1 [K2 [R1 [R2 ->]]]]].
    exists g1, (map (fun c => (j_jid j, c)) Kb ++ K1), K2.
    split; [econstructor; eassumption | split; [exact R2 | apply app_assoc]].
Qed.

(** The parents a run records are the jobs it runs. *)
Lemma runs_sp_parents : forall l g g' K, runs_sp T l g g' K ->
  forall x, In x K -> In (fst x) (map j_jid l).
Proof.
  intros l g g' K H. induction H as [g | j js g0 s' K g2 K' Rb Rs IH]; intros x Hx; [contradiction |].
  apply in_app_or in Hx as [Hx | Hx].
  - apply in_map_iff in Hx as [c [<- _]]. left. reflexivity.
  - right. exact (IH x Hx).
Qed.

(** A state, and the children recorded so far for each parent. *)
Definition astate : Type := (state * (job_id -> list (cmd * list var * state)))%type.

Definition aruns (l : list job) (a a' : astate) : Prop :=
  exists K, runs_sp T l (fst a) (fst a') K /\ snd a' = (fun p => snd a p ++ recs p K).

Lemma aruns_det : forall l a a1 a2, aruns l a a1 -> aruns l a a2 -> a1 = a2.
Proof.
  intros l [g R] [g1 R1] [g2 R2] [K1 [H1 E1]] [K2 [H2 E2]]; simpl in *.
  destruct (runs_sp_det _ _ _ _ _ _ H1 H2) as [<- <-]. subst. reflexivity.
Qed.

Lemma aruns_nil : forall a a', aruns [] a a' <-> a = a'.
Proof.
  intros [g R] [g' R']. split.
  - intros [K [H E]]; simpl in *. inversion H; subst.
    f_equal. extensionality p. symmetry. apply app_nil_r.
  - intros E. injection E as <- <-. exists []. split; [constructor |].
    simpl. extensionality p. symmetry. apply app_nil_r.
Qed.

Lemma aruns_app : forall l1 l2 a a2,
  aruns (l1 ++ l2) a a2 <-> exists a1, aruns l1 a a1 /\ aruns l2 a1 a2.
Proof.
  intros l1 l2 [g R] [g2 R2]. split.
  - intros [K [H E]]; simpl in *.
    destruct (runs_sp_app_inv _ _ _ _ _ H) as [g1 [K1 [K2 [H1 [H2 ->]]]]].
    exists (g1, fun p => R p ++ recs p K1). split.
    + exists K1. split; [exact H1 | reflexivity].
    + exists K2. split; [exact H2 |]. rewrite E. simpl. extensionality p.
      rewrite recs_app, app_assoc. reflexivity.
  - intros [[g1 R1] [[K1 [H1 E1]] [K2 [H2 E2]]]]; simpl in *.
    exists (K1 ++ K2). split; [exact (runs_sp_app T _ _ _ _ _ _ _ H1 H2) |].
    rewrite E2, E1. simpl. extensionality p. rewrite recs_app, app_assoc. reflexivity.
Qed.

Lemma aruns_seq : forall l a a', aruns l a a' -> runs_seq l (fst a) (fst a').
Proof. intros l a a' [K [H _]]. exact (runs_sp_seq _ _ _ _ _ H). Qed.

Lemma aruns_tot : forall l, (forall j g, In j l -> exists g' K, runs_sp T [j] g g' K) ->
  forall a, exists a', aruns l a a'.
Proof.
  induction l as [| j l IH]; intros Ht a; [exists a; apply aruns_nil; reflexivity |].
  destruct (Ht j (fst a) (or_introl eq_refl)) as [g1 [K1 H1]].
  destruct (IH (fun j' g Hj => Ht j' g (or_intror Hj)) (g1, fun p => snd a p ++ recs p K1)) as [a2 H2].
  exists a2. apply (aruns_app [j] l). exists (g1, fun p => snd a p ++ recs p K1).
  split; [exists K1; split; [exact H1 | reflexivity] | exact H2].
Qed.

(** A body without newJob spawns nothing. *)
Lemma multi_no_newjob : forall c s c' s',
  ⟨ c , s ⟩ ↝* ⟨ c' , s' ⟩ -> no_newjob c = true -> no_newjob c' = true.
Proof.
  intros c s c' s' H. induction H as [c s | c s c1 s1 c2 s2 Hs Hm IH]; intros Hn; [exact Hn |].
  apply IH. exact (step_no_newjob _ _ _ _ Hs Hn).
Qed.

Lemma no_newjob_head : forall c, no_newjob c = true -> head_newjob c = None.
Proof.
  induction c; simpl; intros H; try reflexivity; try discriminate.
  apply andb_true_iff in H as [H1 _]. rewrite (IHc1 H1). reflexivity.
Qed.

Lemma run_body_no_newjob : forall c s s' K, no_newjob c = true -> run_body T c s s' K -> K = [].
Proof.
  intros c s s' K Hn H. destruct H as [c s s' R | c s b' s1 tid args rest t s2 K R Hh Ht H];
    [reflexivity |].
  rewrite (no_newjob_head _ (multi_no_newjob _ _ _ _ R Hn)) in Hh. discriminate.
Qed.

Lemma ncb_no_newjob : forall j n, ncb_job j n -> no_newjob (j_body j) = true.
Proof. intros j n [Hb [_ Hn]]. rewrite Hb. exact Hn. Qed.

End Aug.

(* ================================================================= *)
(** * 2. The Fork Tree *)
(* ================================================================= *)

Section Tree.
Variable F : job_id -> list job.

(** Induction on [preorder], through the nested [Forall2]. *)
Section PreInd.
Variable Pr : job -> list job -> Prop.
Hypothesis Hpr : forall j subs, Forall2 Pr (F (j_jid j)) subs -> Pr j (j :: concat subs).

Fixpoint preorder_ind' j L (h : preorder F j L) {struct h} : Pr j L :=
  match h with
  | PO _ j subs f =>
      Hpr j subs
        ((fix go l s (f : Forall2 (preorder F) l s) : Forall2 Pr l s :=
            match f with
            | @Forall2_nil _ _ _ => @Forall2_nil _ _ Pr
            | @Forall2_cons _ _ _ x y l s hx f' =>
                @Forall2_cons _ _ Pr x y l s (preorder_ind' x y hx) (go l s f')
            end) _ _ f)
  end.
End PreInd.

(** [reach j x]: x is in the tree below j. *)
Inductive reach (j : job) : job -> Prop :=
  | R_self : reach j j
  | R_child : forall y x, reach j y -> In x (F (j_jid y)) -> reach j x.

Lemma preorder_head : forall j L, preorder F j L -> In j L.
Proof. intros j L H. inversion H; subst. left. reflexivity. Qed.

Lemma Forall2_concat_in : forall (R : job -> list job -> Prop) l subs x,
  Forall2 R l subs -> In x l -> (forall y L, R y L -> In y L) -> In x (concat subs).
Proof.
  intros R l subs x H. induction H as [| y L l subs Hy H IH]; intros Hx Hh; [contradiction |].
  simpl. apply in_or_app. destruct Hx as [<- | Hx]; [left; exact (Hh _ _ Hy) | right; exact (IH Hx Hh)].
Qed.

Lemma Forall2_in_r : forall (R : job -> list job -> Prop) l subs L,
  Forall2 R l subs -> In L subs -> exists y, In y l /\ R y L.
Proof.
  intros R l subs L H. induction H as [| y L' l subs Hy H IH]; intros HL; [contradiction |].
  destruct HL as [<- | HL]; [exists y; split; [left; reflexivity | exact Hy] |].
  destruct (IH HL) as [y' [Hy' HR]]. exists y'. split; [right; exact Hy' | exact HR].
Qed.

(** The pre-order list holds its root and is closed under children ... *)
Lemma preorder_closed : forall j L, preorder F j L ->
  In j L /\ forall y, In y L -> forall x, In x (F (j_jid y)) -> In x L.
Proof.
  apply (preorder_ind' (fun j L => In j L /\ forall y, In y L -> forall x, In x (F (j_jid y)) -> In x L)).
  intros j subs H. split; [left; reflexivity |]. intros y [<- | Hy] x Hx.
  - right. exact (Forall2_concat_in _ _ _ _ H Hx (fun y L H => proj1 H)).
  - right. apply in_concat in Hy as [L [HL Hy]].
    destruct (Forall2_in_r _ _ _ _ H HL) as [c [_ [_ Hc]]].
    apply in_concat. exists L. split; [exact HL | exact (Hc y Hy x Hx)].
Qed.

Lemma reach_trans : forall a b c, reach a b -> reach b c -> reach a c.
Proof.
  intros a b c H1 H2. induction H2 as [| y x H2 IH Hx]; [exact H1 |].
  exact (R_child a y x IH Hx).
Qed.

(** ... and holds exactly the tree below its root. *)
Lemma preorder_reach : forall j L, preorder F j L -> forall x, In x L <-> reach j x.
Proof.
  intros j L H x. split.
  - revert x. apply (preorder_ind' (fun j L => forall x, In x L -> reach j x)); [| exact H].
    intros j0 subs Hs x [<- | Hx]; [constructor |].
    apply in_concat in Hx as [L0 [HL Hx]].
    destruct (Forall2_in_r _ _ _ _ Hs HL) as [c [Hc Hr]].
    apply (reach_trans _ c); [exact (R_child _ _ _ (R_self _) Hc) | exact (Hr x Hx)].
  - intros Hr. destruct (preorder_closed _ _ H) as [Hj Hc].
    induction Hr as [| y x Hr IH Hx]; [exact Hj | exact (Hc y IH x Hx)].
Qed.

(** The tree is finite when children have larger ids, below a bound. *)
Lemma preorder_exists : forall N : nat, (forall p c, In c (F p) -> (p < j_jid c /\ j_jid c < N)%nat) ->
  forall j, exists L, preorder F j L.
Proof.
  intros N HN.
  assert (H : forall n j, (N - j_jid j < n)%nat -> exists L, preorder F j L).
  { induction n as [| n IH]; intros j Hj; [lia |].
    assert (Hl : forall cs, (forall c, In c cs -> exists L, preorder F c L) ->
                 exists subs, Forall2 (preorder F) cs subs).
    { induction cs as [| c cs IHc]; intros Hc; [exists []; constructor |].
      destruct (Hc c (or_introl eq_refl)) as [L HL].
      destruct (IHc (fun c' H => Hc c' (or_intror H))) as [subs Hs].
      exists (L :: subs). constructor; assumption. }
    destruct (Hl (F (j_jid j))) as [subs Hs].
    - intros c Hc. apply IH. destruct (HN _ _ Hc). lia.
    - exists (j :: concat subs). constructor. exact Hs. }
  intros j. apply (H (S (N - j_jid j))). lia.
Qed.

End Tree.

(* ================================================================= *)
(** * 3. A Run of the Pre-order List Is a Pre-order Run *)
(* ================================================================= *)

Lemma nodup_app_disj : forall (A : Type) (l1 l2 : list A) x, NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof.
  intros A l1 l2 x H. induction l1 as [| y l1 IH]; intros Hx; [contradiction |].
  inversion H as [| ? ? Hn Hnd]; subst. destruct Hx as [<- | Hx]; [| exact (IH Hnd Hx)].
  intros H2. apply Hn. apply in_or_app. right. exact H2.
Qed.

Section TreeRun.
Variable T : task_list.
Variable F : job_id -> list job.

(** Running the pre-order list of a tree with distinct ids, in which
    each node records the children the tree gives it, is a pre-order run
    from the root (or from any job with the root's code and state). *)
Lemma tree_pre_run : forall j P, preorder F j P ->
  NoDup (map j_jid P) -> forall g g' K, runs_sp T P g g' K ->
  (forall q, In q P -> recs (j_jid q) K = map fview (F (j_jid q))) ->
  forall j', fview j' = fview j -> exists L, pre_run T j' g g' L.
Proof.
  apply (preorder_ind' F (fun j P => NoDup (map j_jid P) -> forall g g' K, runs_sp T P g g' K ->
    (forall q, In q P -> recs (j_jid q) K = map fview (F (j_jid q))) ->
    forall j', fview j' = fview j -> exists L, pre_run T j' g g' L)).
  intros j subs HF Hnd g g' K R Hr j' Hv.
  assert (Hsub : forall Fs subs, Forall2 (fun j P => NoDup (map j_jid P) -> forall g g' K,
      runs_sp T P g g' K ->
      (forall q, In q P -> recs (j_jid q) K = map fview (F (j_jid q))) ->
      forall j', fview j' = fview j -> exists L, pre_run T j' g g' L) Fs subs ->
    forall cs g g' K, map fview cs = map fview Fs -> NoDup (map j_jid (concat subs)) ->
    runs_sp T (concat subs) g g' K ->
    (forall q, In q (concat subs) -> recs (j_jid q) K = map fview (F (j_jid q))) ->
    exists Ls, pre_runs T cs g g' Ls).
  { intros Fs subs0 H. induction H as [| f sub Fs subs0 Hp H IH];
      intros cs g0 g1 K0 Hcs Hnd0 R0 Hr0.
    - destruct cs; [| discriminate]. inversion R0; subst. exists []. constructor.
    - destruct cs as [| c cs]; [discriminate |].
      pose proof (f_equal (hd (fview c)) Hcs) as Hc. apply (f_equal (@tl _)) in Hcs. simpl in Hc, Hcs.
      simpl in R0, Hnd0, Hr0. rewrite map_app in Hnd0.
      destruct (runs_sp_app_inv T _ _ _ _ _ R0) as [gm [K1 [K2 [R1 [R2 ->]]]]].
      assert (D : forall q, In q sub -> forall q', In q' (concat subs0) -> j_jid q <> j_jid q').
      { intros q Hq q' Hq' E. apply (nodup_app_disj _ _ _ (j_jid q) Hnd0); [apply in_map; exact Hq |].
        rewrite E. apply in_map. exact Hq'. }
      destruct (Hp (NoDup_app_remove_r _ _ Hnd0) _ _ _ R1) with (j' := c) as [L1 P1].
      { intros q Hq. rewrite <- (Hr0 q (in_or_app _ _ _ (or_introl Hq))), recs_app.
        rewrite (recs_none _ K2); [symmetry; apply app_nil_r |].
        intros x Hx E. apply (runs_sp_parents T _ _ _ _ R2) in Hx. rewrite E in Hx.
        apply in_map_iff in Hx as [q' [Eq Hq']]. exact (D q Hq q' Hq' (eq_sym Eq)). }
      { exact Hc. }
      destruct (IH cs gm g1 K2 Hcs (NoDup_app_remove_l _ _ Hnd0) R2) as [Ls Ps].
      { intros q Hq. rewrite <- (Hr0 q (in_or_app _ _ _ (or_intror Hq))), recs_app.
        rewrite (recs_none _ K1); [reflexivity |].
        intros x Hx E. apply (runs_sp_parents T _ _ _ _ R1) in Hx. rewrite E in Hx.
        apply in_map_iff in Hx as [q' [Eq Hq']]. exact (D q' Hq' q Hq Eq). }
      exists (L1 ++ Ls). econstructor; eassumption. }
  inversion R as [| ? ? ? s' Kj ? K' Rb Rs]; subst.
  simpl in Hnd. inversion Hnd as [| ? ? Hnin Hnd']; subst.
  assert (Hkj : map fview Kj = map fview (F (j_jid j))).
  { rewrite <- (Hr j (or_introl eq_refl)), recs_app, recs_tag.
    rewrite (recs_none _ K'); [symmetry; apply app_nil_r |].
    intros x Hx E. apply (runs_sp_parents T _ _ _ _ Rs) in Hx. rewrite E in Hx. exact (Hnin Hx). }
  destruct (Hsub _ _ HF Kj _ _ K' Hkj Hnd' Rs) as [Ls Ps].
  { intros q Hq. rewrite <- (Hr q (or_intror Hq)), recs_app.
    rewrite (recs_none _ (map _ Kj)); [reflexivity |].
    intros x Hx E. apply in_map_iff in Hx as [c [<- _]]. simpl in E.
    apply Hnin. rewrite E. apply in_map. exact Hq. }
  unfold fview in Hv. injection Hv as Eb Ef El.
  exists (j' :: Ls). econstructor; rewrite ?Eb, ?Ef, ?El; eassumption.
Qed.

End TreeRun.

(* ================================================================= *)
(** * 4. The Jobs of a Trace *)
(* ================================================================= *)

Lemma perm_filter : forall (A : Type) (f : A -> bool) l l', Permutation l l' ->
  Permutation (filter f l) (filter f l').
Proof.
  intros A f l l' H. induction H; simpl; try destruct (f x); try destruct (f y); eauto using Permutation.
Qed.

Lemma SS_filter : forall (R : job -> job -> Prop) f l, StronglySorted R l -> StronglySorted R (filter f l).
Proof.
  intros R f l H. induction H as [| a l H IH Ha]; simpl; [constructor |].
  destruct (f a); [| exact IH]. constructor; [exact IH |].
  rewrite Forall_forall in *. intros x Hx. apply filter_In in Hx as [Hx _]. exact (Ha x Hx).
Qed.

Lemma SS_nodup : forall (R : job -> job -> Prop) l, (forall a, ~ R a a) -> StronglySorted R l -> NoDup l.
Proof.
  intros R l Hirr H. induction H as [| a l H IH Ha]; constructor; [| exact IH].
  intros Hin. rewrite Forall_forall in Ha. exact (Hirr a (Ha a Hin)).
Qed.

Ltac split_all H :=
  repeat match type of H with
  | exists _, _ => destruct H as [? H]
  | _ /\ _ => let H' := fresh in destruct H as [H' H]
  end.

Section TraceJobs.
Variable spec : sched_spec.

Lemma trace_next : forall cfg es cfg', trace spec cfg es cfg' -> (c_next cfg <= c_next cfg')%nat.
Proof.
  intros cfg es cfg' H. induction H as [| cfg1 e cfg2 es cfg3 Hs H IH]; [lia |].
  destruct (step_shape _ _ _ _ Hs) as [_ Sh].
  destruct e; split_all Sh; lia.
Qed.

(** Forks get fresh, increasing ids, above their parent's. *)
Lemma forks_bounds : forall cfg es cfg', trace spec cfg es cfg' -> ids_fresh cfg ->
  (forall q c, In c (forks_of es q) -> q < j_jid c /\ c_next cfg <= j_jid c /\ j_jid c < c_next cfg')%nat /\
  NoDup (map j_jid (forked es)) /\ (forall c, In c (forked es) -> c_next cfg <= j_jid c)%nat.
Proof.
  intros cfg es cfg' H. induction H as [cfg | cfg1 e cfg2 es cfg3 Hs H IH]; intros Hf.
  - split; [intros q c [] | split; [constructor | intros c []]].
  - destruct (IH (step_fresh _ _ _ _ Hs Hf)) as [IH1 [IH2 IH3]].
    pose proof (trace_next _ _ _ H) as Hn3.
    destruct (step_shape _ _ _ _ Hs) as [_ Sh].
    destruct e as [a | a | a | a b | a | a c]; simpl;
      try (split_all Sh;
           split; [intros q c Hc; destruct (IH1 q c Hc) as [? [? ?]]; lia |
                   split; [exact IH2 | intros c Hc; pose proof (IH3 c Hc); lia]]).
    destruct Sh as [k [k' [rest [P1 [P2 [E1 [E2 [_ [Ec [_ En]]]]]]]]]].
    assert (Hq : (a < c_next cfg1)%nat).
    { destruct (actor_running spec _ _ _ a Hs eq_refl) as [j [Hj Ej]]. rewrite <- Ej.
      apply (proj2 Hf). apply in_or_app. left. exact Hj. }
    split; [| split].
    + intros q c' Hc'. destruct (Nat.eqb a q) eqn:Eq.
      * destruct Hc' as [<- | Hc']; [apply Nat.eqb_eq in Eq; subst q; lia |].
        destruct (IH1 q c' Hc') as [? [? ?]]. lia.
      * destruct (IH1 q c' Hc') as [? [? ?]]. lia.
    + constructor; [| exact IH2]. intros Hin. apply in_map_iff in Hin as [c' [E Hc']].
      pose proof (IH3 c' Hc'). lia.
    + intros c' [<- | Hc']; [lia | pose proof (IH3 c' Hc'); lia].
Qed.

Lemma trace_jobs_nodup : forall cfg es cfg', trace spec cfg es cfg' -> ids_fresh cfg ->
  NoDup (map j_jid (trace_jobs cfg es)).
Proof.
  intros cfg es cfg' H Hf. destruct (forks_bounds _ _ _ H Hf) as [_ [H2 H3]].
  unfold trace_jobs. rewrite map_app. apply NoDup_app; [exact (proj1 Hf) | exact H2 |].
  intros a Ha Hb. apply in_map_iff in Ha as [x [<- Hx]]. apply in_map_iff in Hb as [y [Ey Hy]].
  pose proof (proj2 Hf x Hx). pose proof (H3 y Hy). lia.
Qed.

Lemma forks_of_in : forall es q c, In (EFork q c) es -> In c (forks_of es q).
Proof.
  induction es as [| e es IH]; intros q c H; [contradiction |].
  destruct H as [E | H]; [subst e; simpl; rewrite Nat.eqb_refl; left; reflexivity |].
  destruct e; simpl; try exact (IH _ _ H). destruct (Nat.eqb j q); [right |]; exact (IH _ _ H).
Qed.

Lemma forks_of_forked : forall es q c, In c (forks_of es q) -> In c (forked es).
Proof.
  induction es as [| e es IH]; intros q c H; [contradiction |].
  destruct e; simpl in *; try exact (IH _ _ H).
  destruct (Nat.eqb j q); [destruct H as [<- | H]; [left; reflexivity |] |]; right; exact (IH _ _ H).
Qed.

(** Every job a trace forks is in the tree below a job of the start. *)
Lemma trace_reach : forall cfg es cfg', trace spec cfg es cfg' ->
  forall F j0, (forall q c, In (EFork q c) es -> In c (F q)) ->
  (forall a, In a (jids cfg) -> exists y, reach F j0 y /\ j_jid y = a) ->
  forall c, In c (forked es) -> reach F j0 c.
Proof.
  intros cfg es cfg' H. induction H as [| cfg1 e cfg2 es cfg3 Hs H IH]; intros F j0 HF Hj c Hc;
    [contradiction |].
  assert (HF' : forall q c, In (EFork q c) es -> In c (F q)) by (intros q c' Hq; apply HF; right; exact Hq).
  assert (Hpar : forall q c', e = EFork q c' -> reach F j0 c').
  { intros q c' ->. destruct (actor_running spec _ _ _ q Hs eq_refl) as [k [Hk Ek]].
    destruct (Hj q) as [y [Hy Ey]].
    { unfold jids. rewrite <- Ek. apply in_map. apply in_or_app. left. exact Hk. }
    apply (R_child F j0 y c' Hy). rewrite Ey. apply HF. left. reflexivity. }
  assert (Hj2 : forall a, In a (jids cfg2) -> exists y, reach F j0 y /\ j_jid y = a).
  { intros a Ha. unfold jids in Ha. destruct (step_shape _ _ _ _ Hs) as [_ Sh].
    assert (Old : forall x, In x (all_jobs cfg1) -> j_jid x = a -> exists y, reach F j0 y /\ j_jid y = a).
    { intros x Hx <-. apply Hj. apply in_map. exact Hx. }
    apply in_map_iff in Ha as [x [<- Hx]].
    destruct e as [b | b | b | b d | b | b c'].
    + destruct Sh as [k [k' [rest [P1 [P2 [E1 [E2 _]]]]]]].
      apply (Permutation_in _ P2) in Hx as [<- | Hx].
      * apply (Old k); [apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity | congruence].
      * apply (Old x); [apply (Permutation_in _ (Permutation_sym P1)); right; exact Hx | reflexivity].
    + destruct Sh as [k [rest [P1 [E _]]]]. rewrite E in Hx.
      apply (Old x); [apply (Permutation_in _ (Permutation_sym P1)); right; exact Hx | reflexivity].
    + destruct Sh as [P _]. apply (Old x); [apply (Permutation_in _ (Permutation_sym P)); exact Hx | reflexivity].
    + destruct Sh as [P _]. apply (Old x); [apply (Permutation_in _ (Permutation_sym P)); exact Hx | reflexivity].
    + destruct Sh as [P _]. apply (Old x); [apply (Permutation_in _ (Permutation_sym P)); exact Hx | reflexivity].
    + destruct Sh as [k [k' [rest [P1 [P2 [E1 [E2 _]]]]]]].
      apply (Permutation_in _ P2) in Hx as [<- | [<- | Hx]].
      * apply (Old k); [apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity | congruence].
      * exists c'. split; [exact (Hpar b c' eq_refl) | reflexivity].
      * apply (Old x); [apply (Permutation_in _ (Permutation_sym P1)); right; exact Hx | reflexivity]. }
  destruct e; simpl in Hc; try exact (IH F j0 HF' Hj2 c Hc).
  destruct Hc as [<- | Hc]; [exact (Hpar _ _ eq_refl) | exact (IH F j0 HF' Hj2 c Hc)].
Qed.

End TraceJobs.

(* ================================================================= *)
(** * 5. The Recorded Jobs, and Jobs With Nothing to Do *)
(* ================================================================= *)

Section Recorded.
Variable spec : sched_spec.

(** The jobs that have not acted yet. *)
Definition unacted (S : list job_id) (j : job) : bool :=
  if in_dec Nat.eq_dec (j_jid j) S then false else true.

Lemma unacted_true : forall S x, ~ In (j_jid x) S -> unacted S x = true.
Proof. intros S x H. unfold unacted. destruct (in_dec Nat.eq_dec (j_jid x) S); [contradiction | reflexivity]. Qed.

Lemma unacted_false : forall S x, In (j_jid x) S -> unacted S x = false.
Proof. intros S x H. unfold unacted. destruct (in_dec Nat.eq_dec (j_jid x) S); [reflexivity | contradiction]. Qed.

Lemma step_next : forall cfg e cfg2, config_step spec cfg e cfg2 -> (c_next cfg <= c_next cfg2)%nat.
Proof. intros cfg e cfg2 H. exact (trace_next spec _ _ _ (TR_Step _ _ _ _ _ _ H (TR_Refl _ _))). Qed.

Lemma unacted_add : forall a S x, a <> j_jid x -> unacted (a :: S) x = unacted S x.
Proof.
  intros a S x H. destruct (in_dec Nat.eq_dec (j_jid x) S) as [I | I].
  - rewrite (unacted_false S x I), (unacted_false (a :: S) x (or_intror I)). reflexivity.
  - rewrite (unacted_true S x I), (unacted_true (a :: S) x); [reflexivity |].
    intros [E | E]; [exact (H E) | exact (I E)].
Qed.

Lemma filter_add : forall a S rest, ~ In a (map j_jid rest) ->
  filter (unacted (a :: S)) rest = filter (unacted S) rest.
Proof.
  intros a S rest H. apply filter_ext_in. intros x Hx. apply unacted_add.
  intros E. apply H. rewrite E. apply in_map. exact Hx.
Qed.

Lemma perm_head_app : forall (A : list job) x A' l, Permutation A (x :: A') ->
  Permutation (A ++ l) (x :: (A' ++ l)).
Proof. intros A x A' l H. exact (Permutation_app_tail l H). Qed.

(** The jobs not yet acted and those still to be forked are the jobs
    still to be recorded, and jobs with nothing to do. *)
Lemma blk_f_perm : forall S cfg es cfg' B, blk_f spec S cfg es cfg' B -> terminal cfg' -> ids_fresh cfg ->
  (forall a, In a S -> a < c_next cfg)%nat ->
  exists Z, Permutation (filter (unacted S) (all_jobs cfg) ++ forked es) (map fst B ++ Z) /\
            Forall (fun z => j_body z = SKIP) Z.
Proof.
  intros S cfg es cfg' B H. induction H as [S cfg | S cfg j e cfg2 es cfg' B Hstep Ha Hj HjS H IH
                                           | S cfg e cfg2 es cfg' B Hstep He H IH];
    intros Hterm Hf HS.
  - exists []. destruct Hterm as [Hr Hw]. unfold all_jobs. rewrite Hr, Hw. simpl. split; constructor.
  - pose proof (step_next _ _ _ Hstep) as Hn.
    assert (Hjn : (j_jid j < c_next cfg)%nat) by (apply (proj2 Hf); apply in_or_app; left; exact Hj).
    destruct (IH Hterm (step_fresh _ _ _ _ Hstep Hf)) as [Z [HP HZ]].
    { intros a [<- | Ha']; [lia | pose proof (HS a Ha'); lia]. }
    exists Z. split; [| exact HZ]. simpl. eapply perm_trans; [| apply perm_skip; exact HP].
    pose proof (step_shape _ _ _ _ Hstep) as [_ Sh].
    destruct e as [a | a | a | a b | a | a c]; simpl in Ha; try discriminate; injection Ha as Ea; subst a.
    + destruct Sh as [k [k' [rest [P1 [P2 [E1 [E2 _]]]]]]].
      assert (Hk : k = j).
      { apply (nodup_jid_eq (all_jobs cfg)); [exact (proj1 Hf) | apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity
        | apply in_or_app; left; exact Hj | exact E1]. }
      subst k.
      assert (Hnd : NoDup (map j_jid (j :: rest))) by exact (Permutation_NoDup (perm_jids _ _ P1) (proj1 Hf)).
      simpl in Hnd. apply NoDup_cons_iff in Hnd as [Hnin _].
      simpl. apply perm_head_app.
      eapply perm_trans; [apply perm_filter; exact P1 |]. simpl. rewrite (unacted_true _ _ HjS). apply perm_skip.
      eapply perm_trans; [| apply perm_filter; apply Permutation_sym; exact P2]. simpl.
      rewrite (unacted_false (j_jid j :: S) k' (or_introl (eq_sym E2))), (filter_add _ _ _ Hnin). reflexivity.
    + destruct Sh as [k [k' [rest [P1 [P2 [E1 [E2 [_ [Ec [_ En]]]]]]]]]].
      assert (Hk : k = j).
      { apply (nodup_jid_eq (all_jobs cfg)); [exact (proj1 Hf) | apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity
        | apply in_or_app; left; exact Hj | exact E1]. }
      subst k.
      assert (Hnd : NoDup (map j_jid (j :: rest))) by exact (Permutation_NoDup (perm_jids _ _ P1) (proj1 Hf)).
      simpl in Hnd. apply NoDup_cons_iff in Hnd as [Hnin _].
      simpl. eapply perm_trans; [apply Permutation_app_tail; apply perm_filter; exact P1 |]. simpl.
      rewrite (unacted_true _ _ HjS). simpl. apply perm_skip.
      eapply perm_trans; [apply Permutation_sym; apply Permutation_middle |].
      apply (Permutation_app_tail (forked es) (l := c :: filter (unacted S) rest)).
      eapply perm_trans; [| apply perm_filter; apply Permutation_sym; exact P2]. simpl.
      rewrite (unacted_false (j_jid j :: S) k' (or_introl (eq_sym E2))).
      rewrite (unacted_true (j_jid j :: S) c); [rewrite (filter_add _ _ _ Hnin); reflexivity |].
      intros [E | E]; [lia | pose proof (HS _ E); lia].
  - pose proof (step_next _ _ _ Hstep) as Hn.
    destruct (IH Hterm (step_fresh _ _ _ _ Hstep Hf)) as [Z [HP HZ]].
    { intros a Ha'. pose proof (HS a Ha'). lia. }
    pose proof (step_shape _ _ _ _ Hstep) as [_ Sh].
    assert (Same : Permutation (filter (unacted S) (all_jobs cfg) ++ forked (e :: es))
                     (filter (unacted S) (all_jobs cfg2) ++ forked es) ->
                   exists Z, Permutation (filter (unacted S) (all_jobs cfg) ++ forked (e :: es)) (map fst B ++ Z) /\
                             Forall (fun z => j_body z = SKIP) Z).
    { intros P. exists Z. split; [exact (perm_trans P HP) | exact HZ]. }
    destruct e as [a | a | a | a b | a | a c].
    + apply Same. destruct Sh as [k [k' [rest [P1 [P2 [E1 [E2 _]]]]]]]. simpl.
      apply Permutation_app_tail.
      eapply perm_trans; [apply perm_filter; exact P1 |].
      eapply perm_trans; [| apply perm_filter; apply Permutation_sym; exact P2]. simpl.
      pose proof (He a eq_refl) as Ia.
      rewrite (unacted_false S k), (unacted_false S k'); [reflexivity | congruence | congruence].
    + destruct Sh as [k [rest [P1 [E [_ [Hb _]]]]]]. rewrite E in HP.
      destruct (in_dec Nat.eq_dec (j_jid k) S) as [I | I].
      * exists Z. split; [| exact HZ]. simpl. eapply perm_trans; [| exact HP].
        apply Permutation_app_tail. eapply perm_trans; [apply perm_filter; exact P1 |].
        simpl. rewrite (unacted_false S k I). reflexivity.
      * exists (k :: Z). split; [| constructor; assumption]. simpl.
        eapply perm_trans; [apply Permutation_app_tail; apply perm_filter; exact P1 |].
        simpl. rewrite (unacted_true S k I). simpl.
        eapply perm_trans; [apply perm_skip; exact HP |]. apply Permutation_middle.
    + apply Same. destruct Sh as [P _]. apply Permutation_app_tail. apply perm_filter. exact P.
    + apply Same. destruct Sh as [P _]. apply Permutation_app_tail. apply perm_filter. exact P.
    + apply Same. destruct Sh as [P _]. apply Permutation_app_tail. apply perm_filter. exact P.
    + apply Same. destruct Sh as [k [k' [rest [P1 [P2 [E1 [E2 [_ [Ec [_ En]]]]]]]]]]. simpl.
      pose proof (He a eq_refl) as Ia.
      eapply perm_trans; [apply Permutation_app_tail; apply perm_filter; exact P1 |].
      eapply perm_trans; [| apply Permutation_app_tail; apply perm_filter; apply Permutation_sym; exact P2].
      simpl. rewrite (unacted_false S k), (unacted_false S k'); [| congruence | congruence].
      rewrite (unacted_true S c); [apply Permutation_sym; apply Permutation_middle |].
      intros I. pose proof (HS _ I). lia.
Qed.

(** A recorded job has something to do. *)
Lemma blk_f_nonskip : forall S cfg es cfg' B, blk_f spec S cfg es cfg' B -> ids_fresh cfg ->
  forall y, In y (map fst B) -> j_body y <> SKIP.
Proof.
  intros S cfg es cfg' B H. induction H as [S cfg | S cfg j e cfg2 es cfg' B Hstep Ha Hj HjS H IH
                                           | S cfg e cfg2 es cfg' B Hstep He H IH];
    intros Hf y Hy; [contradiction | | exact (IH (step_fresh _ _ _ _ Hstep Hf) y Hy)].
  destruct Hy as [<- | Hy]; [| exact (IH (step_fresh _ _ _ _ Hstep Hf) y Hy)].
  simpl. intros Hs.
  destruct e as [a | a | a | a b | a | a c]; simpl in Ha; try discriminate; injection Ha as Ea; subst a.
  - pose proof (step_shape _ _ _ _ Hstep) as [_ [k [k' [rest [P1 [_ [E1 [_ [_ [Hk [Hst _]]]]]]]]]]].
    assert (k = j) as ->.
    { apply (nodup_jid_eq (all_jobs cfg)); [exact (proj1 Hf) | apply in_or_app; left; exact Hk
        | apply in_or_app; left; exact Hj | exact E1]. }
    rewrite Hs in Hst. exact (skip_stuck _ _ _ Hst).
  - destruct (step_fork _ _ _ _ _ Hstep) as [k [rest [tid [args [body [t [P1 [_ [E1 [Hh _]]]]]]]]]].
    assert (k = j) as ->.
    { apply (nodup_jid_eq (all_jobs cfg)); [exact (proj1 Hf) | apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity
        | apply in_or_app; left; exact Hj | exact E1]. }
    rewrite Hs in Hh. discriminate.
Qed.

End Recorded.

(* ================================================================= *)
(** * 6. (D+) From Footprints *)
(* ================================================================= *)

(** Neither job writes a shared name the other mentions.  A job mentions
    the names of its code, including the guards of its newJobs and the
    arguments they pass ([cbases]). *)
Definition disjoint_fp (a b : job) : Prop :=
  (forall x, In x (shwr a) -> ~ In x (shfp b)) /\ (forall x, In x (shwr b) -> ~ In x (shfp a)).

Lemma recs_tag_other : forall p q cs, q <> p -> recs p (map (fun c => (q, c)) cs) = [].
Proof.
  intros p q cs H. apply recs_none. intros x Hx. apply in_map_iff in Hx as [c [<- _]]. exact H.
Qed.

Section Foot.
Variable T : task_list.

(** A job run as one block changes only the shared names it writes ... *)
Lemma block_unch : forall j g s' K, run_body T (j_body j) (merge (j_frame j) (j_lstate j) g) s' K ->
  forall x, ~ In (base x) (shwr j) -> merge (j_frame j) g s' x = g x.
Proof.
  intros j g s' K H x Hx. unfold merge. destruct (memb (base x) (j_frame j)) eqn:Em; [reflexivity |].
  rewrite (run_body_unch _ _ _ _ _ _ H).
  - unfold merge. rewrite Em. reflexivity.
  - intro Hw. rewrite (outside_frame _ _ Hw Hx) in Em. discriminate.
Qed.

(** ... and depends only on the shared names it mentions. *)
Lemma block_on : forall j g h s' K, run_body T (j_body j) (merge (j_frame j) (j_lstate j) g) s' K ->
  eqon (shfp j) g h ->
  exists s'', run_body T (j_body j) (merge (j_frame j) (j_lstate j) h) s'' K /\
              eqon (cbases (j_body j)) s' s''.
Proof.
  intros j g h s' K H He.
  apply (run_body_on _ _ _ _ _ H _ _ (incl_refl _)).
  intros l Hl. unfold merge. destruct (memb (base l) (j_frame j)) eqn:Em; [reflexivity |].
  apply He. unfold shfp. apply outside_In. split; [exact Hl | apply memb_false; exact Em].
Qed.

(** (D+) holds for two jobs with distinct ids and disjoint footprints. *)
Theorem comm_sp_fp : forall a b, j_jid a <> j_jid b -> disjoint_fp a b -> comm_sp T a b.
Proof.
  intros a b Hne [D1 D2] s s1 s2 K1 K2 R1 R2.
  inversion R1 as [| ? ? ? sa Ka ? K1' Ra R1']; subst.
  inversion R1' as [| ? ? ? sb Kb ? K1'' Rb R1'']; subst.
  inversion R1''; subst.
  inversion R2 as [| ? ? ? sb' Kb' ? K2' Rb' R2']; subst.
  inversion R2' as [| ? ? ? sa' Ka' ? K2'' Ra' R2'']; subst.
  inversion R2''; subst.
  (* a sees the same names in either order *)
  destruct (block_on a s (merge (j_frame b) s sb') sa Ka Ra) as [ta [Ra2 Ea]].
  { intros l Hl. symmetry. apply (block_unch b s sb' Kb' Rb'). intro W. exact (D2 _ W Hl). }
  destruct (run_body_det _ _ _ _ _ _ _ Ra2 Ra') as [<- <-].
  destruct (block_on b s (merge (j_frame a) s sa) sb' Kb' Rb') as [tb [Rb2 Eb]].
  { intros l Hl. symmetry. apply (block_unch a s sa Ka Ra). intro W. exact (D1 _ W Hl). }
  destruct (run_body_det _ _ _ _ _ _ _ Rb2 Rb) as [<- <-].
  split.
  - extensionality x.
    destruct (in_dec string_dec (base x) (shwr a)) as [Ia | Ia].
    + assert (Nb : ~ In (base x) (shwr b)) by (intro W; exact (D1 _ Ia (shwr_shfp _ _ W))).
      rewrite (block_unch b _ _ _ Rb x Nb).
      unfold shwr in Ia. apply outside_In in Ia as [Wa Na].
      unfold merge. apply memb_false in Na. rewrite Na.
      apply Ea. apply writes_cbases. exact Wa.
    + destruct (in_dec string_dec (base x) (shwr b)) as [Ib | Ib].
      * rewrite (block_unch a _ _ _ Ra' x Ia).
        unfold shwr in Ib. apply outside_In in Ib as [Wb Nb].
        unfold merge. apply memb_false in Nb. rewrite Nb.
        symmetry. apply Eb. apply writes_cbases. exact Wb.
      * rewrite (block_unch b _ _ _ Rb x Ib), (block_unch a _ _ _ Ra x Ia).
        rewrite (block_unch a _ _ _ Ra' x Ia), (block_unch b _ _ _ Rb' x Ib). reflexivity.
  - intros p. rewrite !recs_app. simpl. rewrite !app_nil_r.
    destruct (Nat.eq_dec (j_jid a) p) as [<- | Ha].
    + rewrite (recs_tag_other _ _ Kb' (fun E => Hne (eq_sym E))). rewrite app_nil_r. reflexivity.
    + rewrite (recs_tag_other _ _ Ka Ha). rewrite app_nil_r.
      destruct (Nat.eq_dec (j_jid b) p) as [<- | Hb]; [reflexivity |].
      rewrite (recs_tag_other _ _ Kb' Hb). reflexivity.
Qed.

(** A job commutes with itself. *)
Lemma comm_sp_refl : forall a, comm_sp T a a.
Proof.
  intros a s s1 s2 K1 K2 R1 R2. destruct (runs_sp_det T _ _ _ _ _ _ R1 R2) as [<- <-].
  split; reflexivity.
Qed.

End Foot.

(** For the jobs of a trace, whose ids are distinct, (D+) follows from
    disjoint footprints. *)
Lemma fp_comm_trace : forall spec cfg es cfg', trace spec cfg es cfg' -> ids_fresh cfg ->
  let U := trace_jobs cfg es in
  (forall a b, In a U -> In b U -> indep_s spec a b -> disjoint_fp a b) ->
  forall a b, In a U -> In b U -> indep_s spec a b -> comm_sp (c_tasks cfg) a b.
Proof.
  intros spec cfg es cfg' Htr Hf U Hfp a b Ha Hb Hi.
  destruct (Nat.eq_dec (j_jid a) (j_jid b)) as [E | E].
  - rewrite (nodup_jid_eq U a b (trace_jobs_nodup spec _ _ _ Htr Hf) Ha Hb E). apply comm_sp_refl.
  - exact (comm_sp_fp _ a b E (Hfp a b Ha Hb Hi)).
Qed.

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

Lemma eqon_appl : forall l1 l2 g h, eqon (l1 ++ l2) g h -> eqon l1 g h.
Proof. intros l1 l2 g h H l Hl. apply H. apply in_or_app. left. exact Hl. Qed.

Lemma eqon_appr : forall l1 l2 g h, eqon (l1 ++ l2) g h -> eqon l2 g h.
Proof. intros l1 l2 g h H l Hl. apply H. apply in_or_app. right. exact Hl. Qed.

Lemma ceval_on : forall e g h sf sg, eqon (cefp e) g h -> ceval g sf sg e = ceval h sf sg e.
Proof.
  induction e as [n | v | a e1 IH | e1 IH1 e2 IH2 | e1 IH1 e2 IH2 | e1 IH1 e2 IH2
                 | e1 IH1 e2 IH2 | e1 IH1 e2 IH2]; intros g h sf sg H; simpl in *;
    try (rewrite (IH1 g h sf sg (eqon_appl _ _ _ _ H)), (IH2 g h sf sg (eqon_appr _ _ _ _ H));
         reflexivity).
  - reflexivity.
  - destruct v as [x | x | x]; simpl; [apply H; simpl; left; reflexivity | reflexivity | reflexivity].
  - rewrite (IH g h sf sg) by (intros l Hl; apply H; right; exact Hl).
    apply H. simpl. left. reflexivity.
Qed.

Lemma cond_eval_on : forall φ g h sf sg, eqon (cfp φ) g h -> cond_eval g sf sg φ = cond_eval h sf sg φ.
Proof.
  induction φ as [| p IH | p IHp q IHq | p IHp q IHq | e1 e2 | e1 e2 | e1 e2]; intros g h sf sg H;
    simpl in *;
    try (rewrite (ceval_on e1 g h sf sg (eqon_appl _ _ _ _ H)),
                 (ceval_on e2 g h sf sg (eqon_appr _ _ _ _ H)); reflexivity).
  - reflexivity.
  - rewrite (IH g h sf sg H). reflexivity.
  - rewrite (IHp g h sf sg (eqon_appl _ _ _ _ H)), (IHq g h sf sg (eqon_appr _ _ _ _ H)). reflexivity.
  - rewrite (IHp g h sf sg (eqon_appl _ _ _ _ H)), (IHq g h sf sg (eqon_appr _ _ _ _ H)). reflexivity.
Qed.

(** [x] writes no shared name that the condition between [a] and [c]
    reads. *)
Definition cond_disj (spec : sched_spec) (x a c : job) : Prop :=
  forall φ, (sp_cond spec (j_tid a) (j_tid c) = Some φ \/ sp_cond spec (j_tid c) (j_tid a) = Some φ) ->
  forall y, In y (shwr x) -> ~ In y (cfp φ).

(** Then running [x] does not change that condition. *)
Lemma cond_pres_fp : forall spec x a c s s', cond_disj spec x a c -> runs_seq [x] s s' ->
  (cond_s spec a c s -> cond_s spec a c s') /\ (cond_s spec c a s -> cond_s spec c a s').
Proof.
  intros spec x a c s s' D R.
  assert (E : forall φ, (sp_cond spec (j_tid a) (j_tid c) = Some φ \/ sp_cond spec (j_tid c) (j_tid a) = Some φ) ->
              forall sf sg, cond_eval s sf sg φ = cond_eval s' sf sg φ).
  { intros φ Hφ sf sg. apply cond_eval_on. intros l Hl. symmetry. apply (list_unch [x] s s' l R).
    simpl. rewrite app_nil_r. intro W. exact (D _ Hφ _ W Hl). }
  split; intros [φ [Hs He]]; exists φ; split; try exact Hs;
    [rewrite <- (E φ (or_introl Hs)) | rewrite <- (E φ (or_intror Hs))]; exact He.
Qed.

(** The footprint form of (D) on the jobs of a trace. *)
Definition fp_indep (spec : sched_spec) (U : list job) : Prop :=
  forall a b, In a U -> In b U -> indep_s spec a b ->
    disjoint_fp a b /\ forall c, In c U -> cond_disj spec a b c.

(** It gives preservation of conditions. *)
Lemma fp_cond_trace : forall spec U, fp_indep spec U ->
  forall x a c s s', In x U -> In a U -> In c U -> indep_s spec x a -> runs_seq [x] s s' ->
     (cond_s spec a c s -> cond_s spec a c s') /\ (cond_s spec c a s -> cond_s spec c a s').
Proof.
  intros spec U Hfp x a c s s' Hx Ha Hc Hi R.
  exact (cond_pres_fp spec x a c s s' (proj2 (Hfp x a Hx Ha Hi) c Hc) R).
Qed.

(* ================================================================= *)
(** * 6b. A Decidable Check for (D) *)
(* ================================================================= *)

(** The frame that every job of task [t] holds: the task's locals,
    except for the root task, whose job holds nothing. *)
Definition tframe (t : task) : list var := if Nat.eqb (t_id t) 0 then [] else t_locals t.
Definition tfp (t : task) : list var := outside (tframe t) (cbases (t_body t)).
Definition twr (t : task) : list var := outside (tframe t) (writes (t_body t)).

Definition disj_b (xs ys : list var) : bool := forallb (fun x => negb (memb x ys)) xs.

Lemma disj_b_sound : forall xs ys, disj_b xs ys = true -> forall x, In x xs -> ~ In x ys.
Proof.
  intros xs ys H x Hx. unfold disj_b in H. rewrite forallb_forall in H.
  apply memb_false. apply negb_true_iff. exact (H x Hx).
Qed.

Definition cond_ok_b (w : list var) (o : option cond) : bool :=
  match o with Some φ => disj_b w (cfp φ) | None => true end.

(** Tasks [u] and [v] are in [T], neither writes a shared name the other
    mentions, and [u] writes no shared name read by a condition between
    [v] and a task of [T]. *)
Definition tdep_ok (T : task_list) (spec : sched_spec) (u v : task_id) : bool :=
  match find_task T u, find_task T v with
  | Some tu, Some tv =>
      disj_b (twr tu) (tfp tv) && disj_b (twr tv) (tfp tu) &&
      forallb (fun w => cond_ok_b (twr tu) (sp_cond spec v w) && cond_ok_b (twr tu) (sp_cond spec w v))
              (map t_id T)
  | _, _ => false
  end.

Lemma find_task_id : forall T w t, find_task T w = Some t -> t_id t = w /\ In t T.
Proof.
  induction T as [| t0 T IH]; simpl; intros w t H; [discriminate |].
  destruct (Nat.eqb (t_id t0) w) eqn:E.
  - injection H as <-. apply Nat.eqb_eq in E. auto.
  - destruct (IH w t H) as [? ?]. auto.
Qed.

(** [j] runs the whole code of a task of [T] and holds at least its frame. *)
Definition job_of (T : task_list) (j : job) : Prop :=
  exists t, find_task T (j_tid j) = Some t /\ j_body j = t_body t /\ incl (tframe t) (j_frame j).

Lemma job_of_fp : forall T j t, find_task T (j_tid j) = Some t -> j_body j = t_body t ->
  incl (tframe t) (j_frame j) -> incl (shfp j) (tfp t) /\ incl (shwr j) (twr t).
Proof.
  intros T j t _ Hb Hf. unfold shfp, shwr, tfp, twr. rewrite Hb.
  split; intros x Hx; apply outside_In in Hx as [H1 H2]; apply outside_In;
    (split; [exact H1 | intro H3; exact (H2 (Hf x H3))]).
Qed.

Lemma step_tasks : forall spec c e c', config_step spec c e c' -> c_tasks c' = c_tasks c.
Proof. intros spec c e c' H. inversion H; reflexivity. Qed.

(** Every forked job is a whole job of a task of [T]. *)
Lemma forked_job_of : forall spec cfg es cfg', trace spec cfg es cfg' ->
  forall c, In c (forked es) -> job_of (c_tasks cfg) c.
Proof.
  intros spec cfg es cfg' H. induction H as [cfg | cfg1 e cfg2 es cfg3 Hs H IH]; [intros c [] |].
  intros c Hc. rewrite <- (step_tasks _ _ _ _ Hs).
  destruct e; simpl in Hc; try exact (IH c Hc).
  destruct Hc as [<- | Hc]; [| exact (IH c Hc)].
  inversion Hs; subst.
  match goal with Hf : find_task _ _ = Some ?t |- _ =>
    destruct (find_task_id _ _ _ Hf) as [Et _];
    exists t; simpl; rewrite Et; split; [exact Hf | split; [reflexivity |]] end.
  unfold tframe. destruct (Nat.eqb (t_id t) 0); [intros x [] |].
  intros x Hx. apply in_or_app. right. exact Hx.
Qed.

(** The check gives the footprint form of (D) for the jobs of a trace
    whose initial job is the root task's. *)
Theorem tdep_fp_indep : forall spec cfg es cfg' j0, trace spec cfg es cfg' ->
  all_jobs cfg = [j0] -> job_of (c_tasks cfg) j0 ->
  (forall a b, indep_s spec a b -> tdep_ok (c_tasks cfg) spec (j_tid a) (j_tid b) = true) ->
  fp_indep spec (trace_jobs cfg es).
Proof.
  intros spec cfg es cfg' j0 Htr Hall H0 Hck.
  set (T := c_tasks cfg) in *.
  assert (Hj : forall j, In j (trace_jobs cfg es) -> job_of T j).
  { unfold trace_jobs. rewrite Hall. intros j [<- | Hj]; [exact H0 | exact (forked_job_of _ _ _ _ Htr j Hj)]. }
  intros a b Ha Hb Hi. specialize (Hck a b Hi). unfold tdep_ok in Hck.
  destruct (Hj a Ha) as [ta [Fa [Ba Ia]]]. destruct (Hj b Hb) as [tb [Fb [Bb Ib]]].
  rewrite Fa, Fb in Hck. apply andb_prop in Hck as [Hck Hc]. apply andb_prop in Hck as [D1 D2].
  destruct (job_of_fp T a ta Fa Ba Ia) as [FPa WRa]. destruct (job_of_fp T b tb Fb Bb Ib) as [FPb WRb].
  split; [split |].
  - intros x Wx Fx. exact (disj_b_sound _ _ D1 x (WRa x Wx) (FPb x Fx)).
  - intros x Wx Fx. exact (disj_b_sound _ _ D2 x (WRb x Wx) (FPa x Fx)).
  - intros c Hcu φ Hφ y Wy. destruct (Hj c Hcu) as [tc [Fc _]].
    destruct (find_task_id _ _ _ Fc) as [Ec Inc].
    rewrite forallb_forall in Hc.
    assert (Hin : In (j_tid c) (map t_id T)) by (rewrite <- Ec; apply in_map; exact Inc).
    destruct (andb_prop _ _ (Hc _ Hin)) as [C1 C2].
    destruct Hφ as [Hφ | Hφ]; [rewrite Hφ in C1 | rewrite Hφ in C2]; simpl in *;
      [exact (disj_b_sound _ _ C1 y (WRa y Wy)) | exact (disj_b_sound _ _ C2 y (WRa y Wy))].
Qed.

(* ================================================================= *)
(** * 7. Executions Are Pre-order Runs *)
(* ================================================================= *)

Definition nonskip (j : job) : bool := match j_body j with SKIP => false | _ => true end.

Lemma runs_sp_unfilter : forall T l g g' K, runs_sp T (filter nonskip l) g g' K -> runs_sp T l g g' K.
Proof.
  intros T l. induction l as [| a l IH]; intros g g' K H; [exact H |].
  simpl in H. destruct (nonskip a) eqn:E.
  - inversion H as [| ? ? ? s' Kb ? Kr Rb Rs]; subst. econstructor; [exact Rb | exact (IH _ _ _ Rs)].
  - apply (runs_sp_insert T a [] l); [unfold nonskip in E; destruct (j_body a); try discriminate; reflexivity |].
    exact (IH _ _ _ H).
Qed.

Lemma runs_sp_nofork : forall T l g g' K, (forall j, In j l -> no_newjob (j_body j) = true) ->
  runs_sp T l g g' K -> K = [].
Proof.
  intros T l g g' K Hn H. induction H as [g | j js g0 s' K g2 K' Rb Rs IH]; [reflexivity |].
  rewrite (run_body_no_newjob _ _ _ _ _ (Hn j (or_introl eq_refl)) Rb).
  apply IH. intros j' Hj. apply Hn. right. exact Hj.
Qed.

Lemma nodup_map_inj : forall (A B : Type) (f : A -> B) l, NoDup l ->
  (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
Proof.
  intros A B f l H. induction H as [| a l Ha H IH]; intros Hi; simpl; constructor.
  - intros Hin. apply in_map_iff in Hin as [b [E Hb]].
    rewrite (Hi b a (or_intror Hb) (or_introl eq_refl) E) in Hb. exact (Ha Hb).
  - apply IH. intros x y Hx Hy. apply Hi; right; assumption.
Qed.

Lemma filter_unacted_nil : forall l, filter (unacted []) l = l.
Proof.
  induction l as [| x l IH]; [reflexivity |].
  change (filter (unacted []) (x :: l)) with (if unacted [] x then x :: filter (unacted []) l else filter (unacted []) l).
  rewrite (unacted_true [] x (fun H => H)). f_equal. exact IH.
Qed.

Section Exec.
Variable spec : sched_spec.
Variable before : job -> job -> Prop.
Hypothesis before_jid : forall a a' b b', j_jid a = j_jid a' -> j_jid b = j_jid b' ->
  before a b -> before a' b'.
Hypothesis dep_same : forall a a' b b', same a a' -> same b b' ->
  sp_dep spec a b = sp_dep spec a' b'.
Hypothesis before_irrefl : forall a, ~ before a a.
Variable G : is_global.
Variable nb : task_id -> ncb.
Hypothesis Hvalid : forall t t' φ, sp_cond spec t t' = Some φ -> valid_entry G φ (nb t) (nb t').
Hypothesis Hstable : forall tx ta tb φax φbx φba,
  sp_cond spec ta tx = Some φax -> sp_cond spec tb tx = Some φbx -> sp_cond spec tb ta = Some φba ->
  stable3 (nb tx) (nb ta) (nb tb) φax φbx φba.

(** (B'+C') A complete execution from a single initial job [j0], under
    (S+), (D+) and (P), is a pre-order run of [j0] ending in its final
    state.  [B] records each job at its first action, a local step or a
    fork.  The other hypotheses are those of [program_order_ncb], over all
    jobs of the trace, with (D) strengthened to (D+); program order is
    strict, and no job has overtaken another at the start. *)
Theorem trace_pre_run : forall cfg es cfg' B j0,
  c_running cfg = [j0] -> c_waiting cfg = [] -> c_over cfg (j_jid j0) = [] ->
  trace spec cfg es cfg' -> terminal cfg' -> contiguous_f es -> ids_fresh cfg ->
  blk_f spec [] cfg es cfg' B -> waits_complete spec before B ->
  let U := trace_jobs cfg es in
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  (forall a b, In a U -> In b U -> indep_s spec a b -> comm_sp (c_tasks cfg) a b) ->
  (forall x a c s s', In x U -> In a U -> In c U -> indep_s spec x a -> runs_seq [x] s s' ->
     (cond_s spec a c s -> cond_s spec a c s') /\ (cond_s spec c a s -> cond_s spec c a s')) ->
  (forall j g, In j U -> exists g' K, runs_sp (c_tasks cfg) [j] g g' K) ->
  (forall L, preorder (forks_of es) j0 L -> StronglySorted before L) ->
  exists L, pre_run (c_tasks cfg) j0 (c_gstate cfg) (c_gstate cfg') L.
Proof.
  intros cfg es cfg' B j0 Hr Hw Ho Htr Hterm Hc Hf HB Hwc U Hncb Hcomm Hpres Htot Hpre.
  set (T := c_tasks cfg).
  assert (Hall : all_jobs cfg = [j0]) by (unfold all_jobs; rewrite Hr, Hw; reflexivity).
  (* The recorded jobs, in first-action order (part 2). *)
  destruct (first_action_run spec T cfg es cfg' B (conj Htr Hterm) Hc Hf eq_refl HB) as [Hg0 [K [Hch HK]]].
  pose proof (chain_sp_runs T cfg' B K Hch) as RK. rewrite <- Hg0 in RK.
  destruct (blk_f_perm spec [] cfg es cfg' B HB Hterm Hf (fun a H => False_ind _ H)) as [Z [HP HZ]].
  rewrite filter_unacted_nil in HP. change (all_jobs cfg ++ forked es) with U in HP.
  assert (HU1 : incl (map fst B) U).
  { intros y Hy. apply (Permutation_in _ (Permutation_sym HP)). apply in_or_app. left. exact Hy. }
  assert (HndB : NoDup (map fst B)).
  { apply (NoDup_map_inv j_jid). rewrite map_map. exact (blk_f_nodup spec _ _ _ _ _ HB). }
  assert (Hfacts : facts before (indep_s spec) (cond_s spec) (map fst B) (c_gstate cfg)).
  { rewrite Hg0. apply (first_action_facts spec before T cfg es cfg' B before_jid dep_same (conj Htr Hterm)
                          Hc Hf eq_refl); [| exact HB | exact Hwc |].
    - intros j Hj Hne. rewrite Hall in Hj. destruct Hj as [<- | []]. contradiction.
    - intros p t φ Hp Ht. apply no_newjob_head.
      exact (ncb_no_newjob _ _ (Hncb p t φ (HU1 p Hp) (or_introl Ht))). }
  (* The fork tree, and its pre-order list [P]. *)
  destruct (forks_bounds spec cfg es cfg' Htr Hf) as [Hb1 _].
  destruct (preorder_exists (forks_of es) (c_next cfg')
              (fun p c H => let '(conj a (conj _ b)) := Hb1 p c H in conj a b) j0) as [P HPo].
  pose proof (Hpre P HPo) as HsP.
  pose proof (SS_nodup before P before_irrefl HsP) as HndP.
  assert (HPU : forall x, In x P <-> In x U).
  { intros x. rewrite (preorder_reach _ _ _ HPo x). split.
    - intros Hx. destruct Hx as [| y x _ Hx]; unfold U, trace_jobs; apply in_or_app;
        [left; rewrite Hall; left; reflexivity | right; exact (forks_of_forked _ _ _ Hx)].
    - intros Hx. unfold U, trace_jobs in Hx. rewrite Hall in Hx.
      destruct Hx as [<- | Hx]; [constructor |].
      apply (trace_reach spec cfg es cfg' Htr (forks_of es) j0 (forks_of_in es)); [| exact Hx].
      intros a Ha. unfold jids in Ha. rewrite Hall in Ha. destruct Ha as [<- | []].
      exists j0. split; [constructor | reflexivity]. }
  (* Program order on the recorded jobs. *)
  set (can := filter nonskip P).
  assert (Hcan : Permutation (map fst B) can).
  { apply NoDup_Permutation; [exact HndB | apply NoDup_filter; exact HndP |].
    intros x. unfold can. rewrite filter_In, HPU. split.
    - intros Hx. split; [exact (HU1 x Hx) |].
      pose proof (blk_f_nonskip spec _ _ _ _ _ HB Hf x Hx) as Hn.
      unfold nonskip. destruct (j_body x); [contradiction | reflexivity ..].
    - intros [Hx Hn]. apply (Permutation_in _ HP) in Hx. apply in_app_or in Hx as [Hx | Hx]; [exact Hx |].
      rewrite Forall_forall in HZ. unfold nonskip in Hn. rewrite (HZ x Hx) in Hn. discriminate. }
  (* Sort, keeping the children of each parent. *)
  set (condA := fun b a (σ : astate) => cond_s spec b a (fst σ)).
  assert (TotA : forall l, incl l (map fst B) -> forall σ, exists σ', aruns T l σ σ').
  { intros l Hl. apply aruns_tot. intros j g Hj. apply Htot. apply HU1. apply Hl. exact Hj. }
  destruct (TotA can (fun x Hx => Permutation_in _ (Permutation_sym Hcan) Hx)
              (c_gstate cfg, fun _ => [])) as [σ2 R2].
  assert (E : ((c_gstate cfg', fun p => recs p K) : astate) = σ2).
  { refine (sort_correct_r (aruns T) (aruns_det T) (aruns_nil T) (aruns_app T) (map fst B) before
              (indep_s spec) condA (fun a b H => conj (proj2 H) (proj1 H)) _ _ _ _ _
              (map fst B) (c_gstate cfg, fun _ => []) _ can σ2 (incl_refl _) HndB _ _ Hcan
              (SS_filter _ _ _ HsP) R2).
    - intros a b [g R] [g1 R1] [g2 R2'] Ha Hb Hi [K1 [Q1 E1]] [K2 [Q2 E2]]; simpl in *.
      destruct (Hcomm a b (HU1 a Ha) (HU1 b Hb) Hi _ _ _ _ _ Q1 Q2) as [<- Er]. subst.
      f_equal. extensionality p. rewrite Er. reflexivity.
    - intros x a c σ σ' Hx Ha Hc' Hi R. unfold condA.
      exact (Hpres x a c _ _ (HU1 x Hx) (HU1 a Ha) (HU1 c Hc') Hi (aruns_seq T _ _ _ R)).
    - intros b a [g R] [g1 R1] [g2 R2'] Ha Hb Hcd Q1 Q2. unfold condA in Hcd. simpl in Hcd.
      pose proof (ncb_comm_cond spec G nb Hvalid U Hncb b a g g1 g2 (HU1 a Ha) (HU1 b Hb) Hcd
                    (aruns_seq T _ _ _ Q1) (aruns_seq T _ _ _ Q2)) as Eg. simpl in Eg. subst g2.
      destruct Hcd as [φ [Hφ _]].
      pose proof (ncb_no_newjob _ _ (Hncb a _ _ (HU1 a Ha) (or_intror Hφ))) as Na.
      pose proof (ncb_no_newjob _ _ (Hncb b _ _ (HU1 b Hb) (or_introl Hφ))) as Nb.
      assert (Hn1 : forall j, In j [b; a] -> no_newjob (j_body j) = true)
        by (intros j [<- | [<- | []]]; assumption).
      assert (Hn2 : forall j, In j [a; b] -> no_newjob (j_body j) = true)
        by (intros j [<- | [<- | []]]; assumption).
      destruct Q1 as [K1 [Q1 E1]]. destruct Q2 as [K2 [Q2 E2]]. simpl in *.
      rewrite (runs_sp_nofork _ [b; a] _ _ _ Hn1 Q1) in E1.
      rewrite (runs_sp_nofork _ [a; b] _ _ _ Hn2 Q2) in E2.
      subst. reflexivity.
    - intros x a b σ σ' Hx Ha Hb C1 C2 C3 R. unfold condA in *.
      exact (ncb_stab spec nb Hstable U Hncb x a b _ _ (HU1 x Hx) (HU1 a Ha) (HU1 b Hb) C1 C2 C3
               (aruns_seq T _ _ _ R)).
    - intros j σ Hj. apply TotA. intros y [<- | []]. exact Hj.
    - exact (facts_lift astate state fst (aruns T) runs_seq before (indep_s spec) condA (cond_s spec)
               (fun b a s => iff_refl _) (aruns_seq T) (map fst B) (c_gstate cfg, fun _ => []) Hfacts).
    - exists K. split; [exact RK | reflexivity]. }
  destruct R2 as [Kc [Rc Ec]]. rewrite <- E in Rc, Ec. simpl in Rc, Ec.
  (* The sorted run, with the jobs with nothing to do put back, is the pre-order run. *)
  apply (tree_pre_run T (forks_of es) j0 P HPo) with (K := Kc); [| exact (runs_sp_unfilter _ _ _ _ _ Rc) | | reflexivity].
  - apply nodup_map_inj; [exact HndP |]. intros x y Hx Hy Exy.
    apply (nodup_jid_eq U); [exact (trace_jobs_nodup spec _ _ _ Htr Hf) | apply HPU; exact Hx | apply HPU; exact Hy | exact Exy].
  - intros q Hq. rewrite <- recs_forks. rewrite <- (recs_cview _ _ _ HK).
    symmetry. exact (equal_f Ec (j_jid q)).
Qed.

(** The execution ends where the sequential run does: (A2) is gone. *)
Theorem exec_dfs_sp : forall cfg es cfg' B j0 gs kids,
  c_running cfg = [j0] -> c_waiting cfg = [] -> c_over cfg (j_jid j0) = [] ->
  trace spec cfg es cfg' -> terminal cfg' -> contiguous_f es -> ids_fresh cfg ->
  blk_f spec [] cfg es cfg' B -> waits_complete spec before B ->
  let U := trace_jobs cfg es in
  (forall j t φ, In j U -> (sp_cond spec (j_tid j) t = Some φ \/ sp_cond spec t (j_tid j) = Some φ) ->
     ncb_job j (nb (j_tid j))) ->
  (forall a b, In a U -> In b U -> indep_s spec a b -> comm_sp (c_tasks cfg) a b) ->
  (forall x a c s s', In x U -> In a U -> In c U -> indep_s spec x a -> runs_seq [x] s s' ->
     (cond_s spec a c s -> cond_s spec a c s') /\ (cond_s spec c a s -> cond_s spec c a s')) ->
  (forall j g, In j U -> exists g' K, runs_sp (c_tasks cfg) [j] g g' K) ->
  (forall L, preorder (forks_of es) j0 L -> StronglySorted before L) ->
  forall w, of_task (c_tasks cfg) w j0 -> spawn_ok_all (c_tasks cfg) w ->
  dfs_free (c_tasks cfg) j0 (c_gstate cfg) gs kids ->
  c_gstate cfg' = gs.
Proof.
  intros cfg es cfg' B j0 gs kids Hr Hw Ho Htr Hterm Hc Hf HB Hwc U Hncb Hcomm Hpres Htot Hpre
    w Hot Hsp Hdff.
  destruct (trace_pre_run cfg es cfg' B j0 Hr Hw Ho Htr Hterm Hc Hf HB Hwc Hncb Hcomm Hpres Htot Hpre)
    as [L R1].
  pose proof (dfs_pre_run _ _ _ _ _ Hdff w Hot Hsp) as R2.
  exact (proj1 (pre_run_unique _ _ _ _ _ _ _ R1 R2)).
Qed.

End Exec.

(** Footprint.v — Assumption (A1) from a Syntactic Condition

    [dfs] (Sequential.v) asks, at each newJob, that the rest of the
    spawning job commute with the new job's subtree ([swap_ok], (A1)).
    This file derives that premise from footprints:

    - §1–2: a run depends only on the variables its code mentions
      ([cbases]) and changes only those it writes, so two job lists whose
      shared footprints do not conflict can be swapped ([swap_disjoint]).
    - §3: [after_rd]/[after_wr] over-approximate what a task reads and
      writes once it has spawned its first job, and [reach] the tasks (with
      their by-value arguments) that a job of a task can have as
      descendants.
    - §4: [spawn_ok], the syntactic condition: after its first newJob, a
      task reads nothing a descendant writes, and writes nothing a
      descendant mentions, outside the descendant's own frame.  Under it,
      the sequential run without the (A1) premise ([dfs_free]) is a [dfs]
      ([dfs_free_dfs]). *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Logic.FunctionalExtensionality.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Jobs.
Require Import Linearization.
Require Import Overtake.
Require Import Sequential.
Require Import Inline.

Open Scope list_scope.

(* ================================================================= *)
(** * 1. Runs Depend Only on Their Footprint *)
(* ================================================================= *)

(** [s] and [t] agree on the locations of the names in [S]. *)
Definition eqon (S : list var) (s t : state) : Prop :=
  forall l, In (base l) S -> s l = t l.

Lemma writes_cbases : forall c, incl (writes c) (cbases c).
Proof.
  induction c; simpl; unfold incl in *; intros y Hy; try contradiction;
    repeat rewrite in_app_iff in *; firstorder.
Qed.

Lemma strip_cbases : forall c, incl (cbases (strip c)) (cbases c).
Proof.
  induction c; simpl; unfold incl in *; intros y Hy; try contradiction;
    repeat rewrite in_app_iff in *; firstorder.
Qed.

Lemma strip_writes : forall c, writes (strip c) = writes c.
Proof. induction c; simpl; congruence. Qed.

Lemma aeval_on : forall S s t a, incl (abases a) S -> eqon S s t -> aeval s a = aeval t a.
Proof.
  intros S s t a Hi0 He. revert a Hi0.
  assert (L : forall l1 l2 : list var, incl (l1 ++ l2) S -> incl l1 S /\ incl l2 S)
    by (intros l1 l2 H; split; intros y Hy; apply H; apply in_or_app; auto).
  induction a; simpl; intros Hi;
    try (destruct (L _ _ Hi) as [H1 H2]; rewrite (IHa1 H1), (IHa2 H2); reflexivity).
  - reflexivity.
  - apply He. apply Hi. left. reflexivity.
  - rewrite IHa by (intros y Hy; apply Hi; right; exact Hy).
    apply He. apply Hi. left. reflexivity.
  - rewrite IHa by exact Hi. reflexivity.
Qed.

Lemma beval_on : forall S s t b, incl (bbases b) S -> eqon S s t -> beval s b = beval t b.
Proof.
  intros S s t b Hi0 He. revert b Hi0.
  assert (L : forall l1 l2 : list var, incl (l1 ++ l2) S -> incl l1 S /\ incl l2 S)
    by (intros l1 l2 H; split; intros y Hy; apply H; apply in_or_app; auto).
  induction b; simpl; intros Hi;
    try (destruct (L _ _ Hi) as [H1 H2];
         rewrite (aeval_on S s t _ H1 He), (aeval_on S s t _ H2 He); reflexivity);
    try (destruct (L _ _ Hi) as [H1 H2]; rewrite (IHb1 H1), (IHb2 H2); reflexivity).
  - reflexivity.
  - reflexivity.
  - rewrite (IHb Hi). reflexivity.
Qed.

Lemma eqon_update : forall S s t l v, eqon S s t -> eqon S (update s l v) (update t l v).
Proof.
  intros S s t l v He l' Hl'. unfold update. destruct (loc_eqb l' l); [reflexivity | apply He; exact Hl'].
Qed.

Lemma step_on : forall c s c' s', ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ ->
  forall S t, incl (cbases c) S -> eqon S s t ->
  exists t', ⟨ c , t ⟩ ↝ ⟨ c' , t' ⟩ /\ eqon S s' t'.
Proof.
  intros c s c' s' H. induction H; intros S t Hi He; simpl in Hi; unfold incl in Hi.
  - exists (update t x (aeval t a)). split; [constructor |].
    rewrite (aeval_on S s t a) by (try exact He; intros y Hy; apply Hi; right; exact Hy).
    apply eqon_update. exact He.
  - exists (update t (LElem a (aeval t i)) (aeval t e)). split; [constructor |].
    rewrite (aeval_on S s t i), (aeval_on S s t e)
      by (try exact He; intros y Hy; apply Hi; right; apply in_or_app; auto).
    apply eqon_update. exact He.
  - destruct (IHstep S t) as [t' [Ht' He']];
      [intros y Hy; apply Hi; apply in_or_app; left; exact Hy | exact He |].
    exists t'. split; [constructor; exact Ht' | exact He'].
  - exists t. split; [constructor | exact He].
  - exists t. split; [| exact He]. constructor.
    rewrite <- (beval_on S s t b) by (try exact He; intros y Hy; apply Hi; apply in_or_app; auto).
    assumption.
  - exists t. split; [| exact He]. apply S_IfFalse.
    rewrite <- (beval_on S s t b) by (try exact He; intros y Hy; apply Hi; apply in_or_app; auto).
    assumption.
  - exists t. split; [constructor | exact He].
  - exists t. split; [constructor | exact He].
Qed.

Lemma multi_on : forall c s c' s', ⟨ c , s ⟩ ↝* ⟨ c' , s' ⟩ ->
  forall S t, incl (cbases c) S -> eqon S s t ->
  exists t', ⟨ c , t ⟩ ↝* ⟨ c' , t' ⟩ /\ eqon S s' t'.
Proof.
  intros c s c' s' H. induction H as [| c1 s1 c2 s2 c3 s3 Hs Hm IH]; intros S t Hi He.
  - exists t. split; [constructor | exact He].
  - destruct (step_on _ _ _ _ Hs S t Hi He) as [t2 [Ht2 He2]].
    destruct (IH S t2) as [t3 [Ht3 He3]];
      [eapply incl_tran; [eapply step_bases; exact Hs | exact Hi] | exact He2 |].
    exists t3. split; [econstructor; eassumption | exact He3].
Qed.

(* ================================================================= *)
(** * 2. Jobs With Disjoint Footprints Commute *)
(* ================================================================= *)

(** The shared names a job mentions, and those it writes: outside its frame. *)
Definition outside (D : list var) (xs : list var) : list var :=
  filter (fun x => negb (memb x D)) xs.

Definition shfp (j : job) : list var := outside (j_frame j) (cbases (j_body j)).
Definition shwr (j : job) : list var := outside (j_frame j) (writes (j_body j)).
Definition fpl (l : list job) : list var := flat_map shfp l.
Definition wrl (l : list job) : list var := flat_map shwr l.

Lemma outside_In : forall D xs x, In x (outside D xs) <-> In x xs /\ ~ In x D.
Proof.
  intros D xs x. unfold outside. rewrite filter_In, negb_true_iff, memb_false. tauto.
Qed.

Lemma wrl_fpl : forall l x, In x (wrl l) -> In x (fpl l).
Proof.
  intros l x. unfold wrl, fpl. rewrite !in_flat_map. intros [j [Hj Hx]]. exists j.
  split; [exact Hj |]. unfold shwr, shfp in *. rewrite outside_In in *.
  destruct Hx as [Hx Hn]. split; [apply writes_cbases; exact Hx | exact Hn].
Qed.

Lemma shwr_shfp : forall j x, In x (shwr j) -> In x (shfp j).
Proof.
  intros j x Hx. pose proof (wrl_fpl [j] x) as H. simpl in H. rewrite !app_nil_r in H. auto.
Qed.

Lemma job_on : forall j g g' h, runs_seq [j] g g' -> eqon (shfp j) g h ->
  exists h', runs_seq [j] h h' /\ eqon (shfp j) g' h' /\
             (forall l, ~ In (base l) (shwr j) -> h' l = h l).
Proof.
  intros j g g' h R He.
  inversion R as [| ? ? ? s' ? Rj Rn]; subst. inversion Rn; subst.
  set (F := j_frame j) in *.
  destruct (multi_on _ _ _ _ Rj (cbases (j_body j)) (merge F (j_lstate j) h))
    as [t' [Rt Et]].
  - apply strip_cbases.
  - intros l Hl. unfold merge. destruct (memb (base l) F) eqn:Em; [reflexivity |].
    apply He. unfold shfp. apply outside_In. split; [exact Hl | apply memb_false; exact Em].
  - exists (merge F h t'). split; [| split].
    + econstructor; [exact Rt | constructor].
    + intros l Hl. unfold shfp in Hl. apply outside_In in Hl as [Hl Hn].
      unfold merge. apply memb_false in Hn. fold F in Hn. rewrite Hn. apply Et. exact Hl.
    + intros l Hl. unfold merge. destruct (memb (base l) F) eqn:Em; [reflexivity |].
      rewrite (multi_step_unwritten _ _ _ _ _ Rt).
      * unfold merge. rewrite Em. reflexivity.
      * rewrite strip_writes. intro Hw. apply Hl. unfold shwr. apply outside_In.
        split; [exact Hw | apply memb_false; exact Em].
Qed.

Lemma list_on : forall l g g' h, runs_seq l g g' -> eqon (fpl l) g h ->
  exists h', runs_seq l h h' /\ eqon (fpl l) g' h' /\
             (forall x, ~ In (base x) (wrl l) -> h' x = h x).
Proof.
  induction l as [| j js IH]; intros g g' h R He.
  - inversion R; subst. exists h. split; [constructor | split; [exact He | reflexivity]].
  - apply runs_seq_cons in R as [g1 [Rj Rs]].
    assert (Hj : eqon (shfp j) g h)
      by (intros x Hx; apply He; simpl; apply in_or_app; left; exact Hx).
    destruct (job_on _ _ _ _ Rj Hj) as [h1 [Rh1 [E1 U1]]].
    destruct (job_on _ _ _ g Rj (fun _ _ => eq_refl)) as [g1' [Rg1 [_ Ug1]]].
    rewrite (runs_seq_det _ _ _ _ Rg1 Rj) in Ug1.
    destruct (IH g1 g' h1) as [h' [Rh' [E' U']]]; [exact Rs | |].
    + intros x Hx. destruct (in_dec string_dec (base x) (shfp j)) as [Hin | Hout];
        [apply E1; exact Hin |].
      assert (Hw : ~ In (base x) (shwr j))
        by (intro Hw; apply Hout; apply shwr_shfp; exact Hw).
      rewrite Ug1, U1 by exact Hw. apply He. simpl. apply in_or_app. right. exact Hx.
    + destruct (IH g1 g' g1 Rs (fun _ _ => eq_refl)) as [g'' [Rg'' [_ Ug']]].
      rewrite (runs_seq_det _ _ _ _ Rg'' Rs) in Ug'.
      exists h'. split; [| split].
      * apply runs_seq_cons. exists h1. split; assumption.
      * intros x Hx. simpl in Hx. apply in_app_or in Hx.
        destruct (in_dec string_dec (base x) (fpl js)) as [Hin | Hout]; [apply E'; exact Hin |].
        destruct Hx as [Hx | Hx]; [| contradiction].
        assert (Hw : ~ In (base x) (wrl js)) by (intro Hw; apply Hout; apply wrl_fpl; exact Hw).
        rewrite Ug', U' by exact Hw. apply E1. exact Hx.
      * intros x Hx. simpl in Hx. rewrite U', U1; [reflexivity | |];
          intro H; apply Hx; apply in_or_app; auto.
Qed.

(** What a run leaves unchanged. *)
Lemma list_unch : forall l g g' x, runs_seq l g g' -> ~ In (base x) (wrl l) -> g' x = g x.
Proof.
  intros l g g' x R Hx.
  destruct (list_on l g g' g R (fun _ _ => eq_refl)) as [g'' [R' [_ U]]].
  rewrite (runs_seq_det _ _ _ _ R R'). apply U. exact Hx.
Qed.

(** (A1) from footprints: the rest of the parent [jr] writes nothing the
    subtree mentions, and the subtree writes nothing [jr] mentions. *)
Theorem swap_disjoint : forall sub jr g1,
  (forall x, In x (wrl sub) -> ~ In x (shfp jr)) ->
  (forall x, In x (shwr jr) -> ~ In x (fpl sub)) ->
  swap_ok sub jr g1.
Proof.
  intros sub jr g1 D1 D2 g' R.
  apply runs_seq_app in R as [g2 [Rs Rj]].
  (* jr from g1 *)
  assert (E1 : eqon (fpl [jr]) g2 g1).
  { intros x Hx. simpl in Hx. rewrite app_nil_r in Hx. apply (list_unch sub g1 g2 x Rs).
    intro Hw. exact (D1 _ Hw Hx). }
  destruct (list_on _ _ _ _ Rj E1) as [h1 [Rh1 [Eh1 Uh1]]].
  (* the subtree from there *)
  assert (E2 : eqon (fpl sub) g1 h1).
  { intros x Hx. symmetry. apply Uh1. simpl. rewrite app_nil_r. intro Hw. exact (D2 _ Hw Hx). }
  destruct (list_on _ _ _ _ Rs E2) as [k [Rk [Ek Uk]]].
  apply runs_seq_cons. exists h1. split; [exact Rh1 |].
  replace g' with k; [exact Rk |].
  extensionality x.
  destruct (in_dec string_dec (base x) (fpl sub)) as [Hin | Hout].
  - rewrite <- (Ek x Hin). symmetry. apply (list_unch [jr] g2 g' x Rj).
    simpl. rewrite app_nil_r. intro Hw. exact (D2 _ Hw Hin).
  - assert (Hw : ~ In (base x) (wrl sub)) by (intro Hw; apply Hout; apply wrl_fpl; exact Hw).
    rewrite (Uk x Hw).
    destruct (in_dec string_dec (base x) (fpl [jr])) as [Jin | Jout]; [symmetry; apply Eh1; exact Jin |].
    assert (Jw : ~ In (base x) (wrl [jr])) by (intro J; apply Jout; apply wrl_fpl; exact J).
    rewrite (Uh1 x Jw), (list_unch [jr] g2 g' x Rj Jw), (list_unch sub g1 g2 x Rs Hw).
    reflexivity.
Qed.

(* ================================================================= *)
(** * 3. What a Task Touches After Spawning, and What It Spawns *)
(* ================================================================= *)

(** The names that code may read or write once it has run a newJob, and
    those it may write: the code after the first newJob, and the whole
    body of a loop that contains one. *)
Fixpoint after_rd (c : cmd) : list var :=
  match c with
  | CSeq c1 c2 => if no_newjob c1 then after_rd c2 else after_rd c1 ++ cbases c2
  | CIf _ c1 c2 => after_rd c1 ++ after_rd c2
  | CWhile b c1 => if no_newjob c1 then [] else bbases b ++ cbases c1
  | CNCB _ _ c1 => after_rd c1
  | _ => []
  end.

Fixpoint after_wr (c : cmd) : list var :=
  match c with
  | CSeq c1 c2 => if no_newjob c1 then after_wr c2 else after_wr c1 ++ writes c2
  | CIf _ c1 c2 => after_wr c1 ++ after_wr c2
  | CWhile b c1 => if no_newjob c1 then [] else writes c1
  | CNCB _ _ c1 => after_wr c1
  | _ => []
  end.

Lemma after_rd_incl : forall c, incl (after_rd c) (cbases c).
Proof.
  induction c; simpl; intros y Hy; try contradiction;
    try destruct (no_newjob c1); try destruct (no_newjob c); try contradiction;
    repeat rewrite in_app_iff in *; firstorder.
Qed.

Lemma after_wr_incl : forall c, incl (after_wr c) (writes c).
Proof.
  induction c; simpl; intros y Hy; try contradiction;
    try destruct (no_newjob c1); try destruct (no_newjob c); try contradiction;
    repeat rewrite in_app_iff in *; firstorder.
Qed.

Lemma step_after : forall c s c' s', ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ ->
  incl (after_rd c') (after_rd c) /\ incl (after_wr c') (after_wr c).
Proof.
  intros c s c' s' H. induction H as [| | c1 c1' c2 s s' Hs [IHr IHw] | | | | b c s | ];
    simpl; try (split; intros y Hy; contradiction); try (split; apply incl_refl).
  - destruct (no_newjob c1') eqn:E'; destruct (no_newjob c1) eqn:E.
    + split; apply incl_refl.
    + split; intros y Hy; apply in_or_app; right;
        [apply after_rd_incl | apply after_wr_incl]; exact Hy.
    + rewrite (step_no_newjob _ _ _ _ Hs E) in E'. discriminate.
    + split; intros y Hy; apply in_app_or in Hy as [Hy | Hy]; apply in_or_app; auto.
  - split; intros y Hy; apply in_or_app; auto.
  - split; intros y Hy; apply in_or_app; auto.
  - destruct (no_newjob c); simpl; [split; intros y Hy; contradiction |].
    pose proof (after_rd_incl c) as Ir. pose proof (after_wr_incl c) as Iw. unfold incl in *.
    split; intros y Hy; repeat rewrite in_app_iff in *; simpl in *; firstorder.
Qed.

Lemma multi_after : forall c s c' s', ⟨ c , s ⟩ ↝* ⟨ c' , s' ⟩ ->
  incl (after_rd c') (after_rd c) /\ incl (after_wr c') (after_wr c).
Proof.
  intros c s c' s' H. induction H as [| c1 s1 c2 s2 c3 s3 Hs Hm [IHr IHw]].
  - split; apply incl_refl.
  - destruct (step_after _ _ _ _ Hs) as [Sr Sw].
    split; eapply incl_tran; eassumption.
Qed.

(** What runs after a newJob is covered. *)
Lemma head_after : forall c w a rest, head_newjob c = Some (w, a, rest) ->
  incl (cbases rest) (after_rd c) /\ incl (writes rest) (after_wr c).
Proof.
  intros c; induction c; simpl; intros wq aq rest H; try discriminate.
  - destruct (head_newjob c1) as [[[w' a'] c1'] |] eqn:E; [| discriminate].
    injection H as -> -> <-.
    destruct (head_shape _ _ _ _ E) as [_ [_ [_ [Hn _]]]]. rewrite Hn.
    destruct (IHc1 _ _ _ eq_refl) as [Ir Iw]. simpl.
    split; intros y Hy; apply in_app_or in Hy as [Hy | Hy]; apply in_or_app; auto.
  - injection H as -> -> <-. simpl. split; intros y Hy; contradiction.
Qed.

(** newJob(u, a) occurs in [c]. *)
Fixpoint nj_in (u : nat) (a : list var) (c : cmd) : Prop :=
  match c with
  | CNewJob u' a' => u = u' /\ a = a'
  | CSeq c1 c2 | CIf _ c1 c2 => nj_in u a c1 \/ nj_in u a c2
  | CWhile _ c1 | CNCB _ _ c1 => nj_in u a c1
  | _ => False
  end.

Lemma nj_all_in : forall P c, (forall u a, nj_in u a c -> P u a) -> nj_all P c.
Proof.
  intros P c. induction c; simpl; intros H; firstorder.
Qed.

Section Syn.
Variable T : task_list.

(** A job of task [w] can have a descendant of task [u] spawned with
    arguments [a]. *)
Inductive reach : task_id -> task_id -> list var -> Prop :=
  | R_dir : forall w tw u a, find_task T w = Some tw -> nj_in u a (t_body tw) -> reach w u a
  | R_tr : forall w u a v b, reach w u a -> reach u v b -> reach w v b.

(* ================================================================= *)
(** * 4. The Syntactic Condition Implies (A1) *)
(* ================================================================= *)

(* BEGIN fp:spawn_ok *)
(** After its first newJob, task [w] reads nothing that a descendant
    writes and writes nothing that a descendant reads or writes, outside
    the descendant's frame (its by-value arguments and its locals). *)
Definition spawn_ok (w : task_id) : Prop :=
  forall tw, find_task T w = Some tw ->
  forall u a tu, reach w u a -> find_task T u = Some tu ->
    (forall x, In x (outside (a ++ t_locals tu) (writes (t_body tu))) -> ~ In x (after_rd (t_body tw))) /\
    (forall x, In x (outside (a ++ t_locals tu) (cbases (t_body tu))) -> ~ In x (after_wr (t_body tw))).
(* END fp:spawn_ok *)

(** [w] and every task it can spawn satisfy [spawn_ok]. *)
Definition spawn_ok_all (w : task_id) : Prop :=
  spawn_ok w /\ forall u a, reach w u a -> spawn_ok u.

(** The sequential run of Sequential.v without the (A1) premise. *)
Inductive dfs_free : job -> state -> state -> list job -> Prop :=
  | DFF_Done : forall j g s',
      ⟨ j_body j , merge (j_frame j) (j_lstate j) g ⟩ ↝* ⟨ SKIP , s' ⟩ ->
      dfs_free j g (merge (j_frame j) g s') []
  | DFF_Fork : forall j g b' s1 tid args rest t g2 g3 kids1 kids2,
      ⟨ j_body j , merge (j_frame j) (j_lstate j) g ⟩ ↝* ⟨ b' , s1 ⟩ ->
      head_newjob b' = Some (tid, args, rest) ->
      find_task T tid = Some t ->
      dfs_free (mk_child 0%nat t args s1) (merge (j_frame j) g s1) g2 kids1 ->
      dfs_free (cont j s1 rest) g2 g3 kids2 ->
      dfs_free j g g3 (mk_child 0%nat t args s1 :: kids1 ++ kids2).

(** [j] runs code of task [w]. *)
Definition of_task (w : task_id) (j : job) : Prop :=
  exists tw, find_task T w = Some tw /\
    incl (after_rd (j_body j)) (after_rd (t_body tw)) /\
    incl (after_wr (j_body j)) (after_wr (t_body tw)) /\
    nj_all (reach w) (j_body j).

Definition spawned (w : task_id) (k : job) : Prop :=
  exists u a tu s, reach w u a /\ find_task T u = Some tu /\ k = mk_child 0%nat tu a s.

Lemma of_task_root : forall w tw j, find_task T w = Some tw -> j_body j = t_body tw -> of_task w j.
Proof.
  intros w tw j Hf Hb. exists tw. rewrite Hb.
  split; [exact Hf | split; [apply incl_refl | split; [apply incl_refl |]]].
  apply nj_all_in. intros u a Hin. eapply R_dir; eassumption.
Qed.

(* BEGIN fp:dfs_free_dfs *)
Theorem dfs_free_dfs : forall j g g' kids, dfs_free j g g' kids ->
  forall w, of_task w j -> spawn_ok_all w ->
  dfs T j g g' kids /\ Forall (spawned w) kids.
(* END fp:dfs_free_dfs *)
Proof.
  intros j g g' kids H.
  induction H as [j g s' R
                 | j g b' s1 tid args rest t g2 g3 kids1 kids2 R Hh Ht D1 IH1 D2 IH2];
    intros w Hw Hc.
  - split; [constructor; exact R | constructor].
  - destruct Hw as [tw [Htw [Ar [Aw Nj]]]].
    destruct (multi_shape _ _ _ _ R) as [_ [_ [_ [_ Hnj]]]].
    destruct (head_shape _ _ _ _ Hh) as [_ [_ [_ [_ Hp]]]].
    destruct (Hp (reach w) (Hnj (reach w) Nj)) as [Rch Njr].
    destruct (multi_after _ _ _ _ R) as [Mr Mw].
    destruct (head_after _ _ _ _ Hh) as [Hr Hwr].
    (* the child runs code of task tid *)
    assert (Cc : spawn_ok_all tid).
    { destruct Hc as [_ Hr']. split; [exact (Hr' _ _ Rch) |].
      intros u a Hra. apply (Hr' u a). eapply R_tr; eassumption. }
    destruct (IH1 tid (of_task_root tid t (mk_child 0%nat t args s1) Ht eq_refl) Cc) as [D1' F1].
    (* the continuation runs code of task w *)
    assert (Kt : of_task w (cont j s1 rest)).
    { exists tw. unfold cont. simpl. split; [exact Htw | split; [| split]].
      - intros y Hy. apply Ar. apply Mr. apply Hr. apply after_rd_incl. exact Hy.
      - intros y Hy. apply Aw. apply Mw. apply Hwr. apply after_wr_incl. exact Hy.
      - exact Njr. }
    destruct (IH2 w Kt Hc) as [D2' F2].
    assert (Fsub : Forall (spawned w) (mk_child 0%nat t args s1 :: kids1)).
    { constructor; [exists tid, args, t, s1; auto |].
      eapply Forall_impl; [| exact F1].
      intros k [u [a [tu [s [Hr1 [Hf ->]]]]]]. exists u, a, tu, s.
      split; [eapply R_tr; eassumption | auto]. }
    rewrite Forall_forall in Fsub.
    split.
    + eapply DFS_Fork; try eassumption. apply swap_disjoint.
      * intros x Hx Hj. unfold wrl in Hx. apply in_flat_map in Hx as [k [Hk Hx]].
        destruct (Fsub k Hk) as [u [a [tu [s [Hr1 [Hf ->]]]]]].
        destruct (proj1 Hc tw Htw u a tu Hr1 Hf) as [N1 _].
        apply (N1 x Hx). unfold shfp in Hj. apply outside_In in Hj as [Hj _].
        apply Ar. apply Mr. apply Hr. exact Hj.
      * intros x Hx Hs. unfold fpl in Hs. apply in_flat_map in Hs as [k [Hk Hs]].
        destruct (Fsub k Hk) as [u [a [tu [s [Hr1 [Hf ->]]]]]].
        destruct (proj1 Hc tw Htw u a tu Hr1 Hf) as [_ N2].
        apply (N2 x Hs). unfold shwr in Hx. apply outside_In in Hx as [Hx _].
        apply Aw. apply Mw. apply Hwr. exact Hx.
    + rewrite <- Forall_forall in Fsub. inversion Fsub; subst.
      constructor; [assumption | apply Forall_app; split; assumption].
Qed.

End Syn.

(* ================================================================= *)
(** * 5. Checking the Condition *)
(* ================================================================= *)

Fixpoint nj_list (c : cmd) : list (task_id * list var) :=
  match c with
  | CNewJob u a => [(u, a)]
  | CSeq c1 c2 | CIf _ c1 c2 => nj_list c1 ++ nj_list c2
  | CWhile _ c1 | CNCB _ _ c1 => nj_list c1
  | _ => []
  end.

Lemma nj_in_list : forall u a c, nj_in u a c -> In (u, a) (nj_list c).
Proof.
  intros u a c. induction c; simpl; intros H; try contradiction;
    try (apply in_or_app; destruct H; auto); auto.
  destruct H as [-> ->]. left. reflexivity.
Qed.

Definition site_eq_dec : forall p q : task_id * list var, {p = q} + {p <> q}.
Proof. decide equality; [apply list_eq_dec; apply string_dec | apply Nat.eq_dec]. Defined.

Definition inclb (l1 l2 : list (task_id * list var)) : bool :=
  forallb (fun p => if in_dec site_eq_dec p l2 then true else false) l1.

Lemma inclb_incl : forall l1 l2, inclb l1 l2 = true -> incl l1 l2.
Proof.
  intros l1 l2 H p Hp. unfold inclb in H. rewrite forallb_forall in H.
  specialize (H p Hp). destruct (in_dec site_eq_dec p l2); [assumption | discriminate].
Qed.

Section Check.
Variable T : task_list.

Definition sites (x : task_id) : list (task_id * list var) :=
  match find_task T x with Some tx => nj_list (t_body tx) | None => [] end.

(** A candidate for the spawn closure of [x], [n] levels deep.  It need
    not be exact: [closed] checks that it is closed. *)
Fixpoint cert (n : nat) (x : task_id) : list (task_id * list var) :=
  match n with
  | O => []
  | S n' => sites x ++ flat_map (fun p => cert n' (fst p)) (sites x)
  end.

Definition closed (n : nat) (x : task_id) : bool :=
  inclb (sites x) (cert n x) && forallb (fun p => inclb (cert n (fst p)) (cert n x)) (cert n x).

Definition disj_ok (tw tu : task) (a : list var) : bool :=
  forallb (fun x => negb (memb x (after_rd (t_body tw)))) (outside (a ++ t_locals tu) (writes (t_body tu))) &&
  forallb (fun x => negb (memb x (after_wr (t_body tw)))) (outside (a ++ t_locals tu) (cbases (t_body tu))).

Definition ok_from (n : nat) (x : task_id) : bool :=
  match find_task T x with
  | None => true
  | Some tx => forallb (fun p => match find_task T (fst p) with
                                 | Some tu => disj_ok tx tu (snd p)
                                 | None => true end) (cert n x)
  end.

(* BEGIN fp:check *)
Definition spawn_ok_allb (n : nat) (w : task_id) : bool :=
  let D := w :: map fst (cert n w) in
  forallb (closed n) D && forallb (ok_from n) D.
(* END fp:check *)

Lemma reach_cert : forall n w x u a,
  let D := w :: map fst (cert n w) in
  forallb (closed n) D = true -> reach T x u a -> In x D -> In (u, a) (cert n x).
Proof.
  intros n w x u a D Hc H. rewrite forallb_forall in Hc.
  (* D is closed under the closure *)
  assert (HD : forall y p, In y D -> In p (cert n y) -> In (fst p) D).
  { intros y p Hy Hp. right. apply in_map.
    destruct Hy as [<- | Hy]; [exact Hp |].
    apply in_map_iff in Hy as [q [<- Hq]].
    pose proof (Hc w (or_introl eq_refl)) as Cw. unfold closed in Cw.
    apply andb_true_iff in Cw as [_ Cw]. rewrite forallb_forall in Cw.
    apply (inclb_incl _ _ (Cw q Hq)). exact Hp. }
  induction H as [x tx u a Hf Hin | x u a v b H1 IH1 H2 IH2]; intros Hx.
  - pose proof (Hc x Hx) as Cx. unfold closed in Cx. apply andb_true_iff in Cx as [Cx _].
    apply (inclb_incl _ _ Cx). unfold sites. rewrite Hf. apply nj_in_list. exact Hin.
  - pose proof (IH1 Hx) as Hu.
    pose proof (IH2 (HD x (u, a) Hx Hu)) as Hv.
    pose proof (Hc x Hx) as Cx. unfold closed in Cx. apply andb_true_iff in Cx as [_ Cx].
    rewrite forallb_forall in Cx. apply (inclb_incl _ _ (Cx (u, a) Hu)). exact Hv.
Qed.

Theorem spawn_ok_allb_sound : forall n w, spawn_ok_allb n w = true -> spawn_ok_all T w.
Proof.
  intros n w H. unfold spawn_ok_allb in H. apply andb_true_iff in H as [Hc Ho].
  set (D := w :: map fst (cert n w)) in *.
  assert (Ok : forall x, In x D -> spawn_ok T x).
  { intros x Hx tx Htx u a tu Hr Htu.
    pose proof (reach_cert n w x u a Hc Hr Hx) as Hin.
    rewrite forallb_forall in Ho. pose proof (Ho x Hx) as Ox. unfold ok_from in Ox.
    rewrite Htx, forallb_forall in Ox. specialize (Ox _ Hin). simpl in Ox. rewrite Htu in Ox.
    unfold disj_ok in Ox. apply andb_true_iff in Ox as [O1 O2]. rewrite forallb_forall in O1, O2.
    split; intros y Hy Hy'.
    - specialize (O1 y Hy). rewrite negb_true_iff, memb_false in O1. contradiction.
    - specialize (O2 y Hy). rewrite negb_true_iff, memb_false in O2. contradiction. }
  split; [apply Ok; left; reflexivity |].
  intros u a Hr. apply Ok. right.
  apply (in_map fst (cert n w) (u, a)). exact (reach_cert n w w u a Hc Hr (or_introl eq_refl)).
Qed.

End Check.

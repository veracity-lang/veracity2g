(** Inline.v — The Sequential Run Is the Original Program

    [dfs] (Sequential.v) runs the job-generating program one job at a time:
    a job runs up to a newJob, the child runs with its subtree, then the
    job continues.  Each job works on its own frame (by-value arguments and
    body locals) merged with the shared state.  The original program
    instead runs the inlined code on a single state.

    Main result ([dfs_sim]): the two end in states that agree outside [X],
    the variables local to NCB bodies, if
    - code outside NCBs neither reads nor writes [X] and contains no inline
      NCB ([code_ok], first case);
    - an NCB body does not depend on the initial values of [X]: it
      initializes its locals before reading them ([insensitive]);
    - no job's subtree writes a variable that the job received by value
      ([args_ro]; JobGen's [deps] guarantees it, see [build_args_ro]).
    These are assumption (A2) in the paper. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Jobs.
Require Import JobGen.
Require Import Linearization.
Require Import Sequential.

Open Scope string_scope.
Open Scope list_scope.

(* ================================================================= *)
(** * 1. Variables a Command Touches *)
(* ================================================================= *)

(** Every variable an expression reads, arrays included. *)
Fixpoint abases (a : aexp) : list var :=
  match a with
  | ANum _ => []
  | AVar x => [x]
  | AArr x e => x :: abases e
  | APlus a1 a2 | AMinus a1 a2 | AMult a1 a2 | ADiv a1 a2 | AMod a1 a2 =>
      abases a1 ++ abases a2
  | AFun _ e => abases e
  end.

Fixpoint bbases (b : bexp) : list var :=
  match b with
  | BTrue | BFalse => []
  | BEq a1 a2 | BLe a1 a2 | BLt a1 a2 => abases a1 ++ abases a2
  | BNot b1 => bbases b1
  | BAnd b1 b2 | BOr b1 b2 => bbases b1 ++ bbases b2
  end.

(** Every variable a command reads or writes, and the arguments of its
    newJobs. *)
Fixpoint cbases (c : cmd) : list var :=
  match c with
  | CSkip => []
  | CAsgn x a => x :: abases a
  | CStore a i e => a :: abases i ++ abases e
  | CSeq c1 c2 => cbases c1 ++ cbases c2
  | CIf b c1 c2 => bbases b ++ cbases c1 ++ cbases c2
  | CWhile b c1 => bbases b ++ cbases c1
  | CNCB _ ps c1 => ps ++ cbases c1
  | CNewJob _ args => args
  end.

Fixpoint no_ncb (c : cmd) : bool :=
  match c with
  | CNCB _ _ _ => false
  | CSeq c1 c2 | CIf _ c1 c2 => no_ncb c1 && no_ncb c2
  | CWhile _ c1 => no_ncb c1
  | _ => true
  end.

(** Every newJob(w, args) in [c] satisfies [P w args]. *)
Fixpoint nj_all (P : nat -> list var -> Prop) (c : cmd) : Prop :=
  match c with
  | CNewJob w args => P w args
  | CSeq c1 c2 | CIf _ c1 c2 => nj_all P c1 /\ nj_all P c2
  | CWhile _ c1 | CNCB _ _ c1 => nj_all P c1
  | _ => True
  end.

Definition avoids (X : list var) (c : cmd) : Prop :=
  forall x, In x (cbases c) -> ~ In x X.

(** Two states agree outside [X]. *)
Definition agree (X : list var) (s t : state) : Prop :=
  forall l, ~ In (base l) X -> s l = t l.

(* ================================================================= *)
(** * 2. Steps Preserve the Shape of the Code *)
(* ================================================================= *)

Lemma step_no_ncb : forall c s c' s',
  ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ -> no_ncb c = true -> no_ncb c' = true.
Proof.
  intros c s c' s' H. induction H; simpl; intros Hn;
    repeat rewrite andb_true_iff in *; intuition (try discriminate).
Qed.

Lemma step_bases : forall c s c' s',
  ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ -> incl (cbases c') (cbases c).
Proof.
  intros c s c' s' H. induction H; simpl; unfold incl in *; intros y Hy;
    repeat rewrite in_app_iff in *; firstorder.
Qed.

Lemma step_nj : forall P c s c' s',
  ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ -> nj_all P c -> nj_all P c'.
Proof.
  intros P c s c' s' H. induction H; simpl; intros Hn; try tauto.
Qed.

Lemma step_no_newjob : forall c s c' s',
  ⟨ c , s ⟩ ↝ ⟨ c' , s' ⟩ -> no_newjob c = true -> no_newjob c' = true.
Proof.
  intros c s c' s' H. induction H; simpl; intros Hn;
    repeat rewrite andb_true_iff in *; intuition (try discriminate).
Qed.

Lemma multi_shape : forall c s c' s',
  ⟨ c , s ⟩ ↝* ⟨ c' , s' ⟩ ->
  incl (cbases c') (cbases c) /\ incl (writes c') (writes c) /\
  (no_ncb c = true -> no_ncb c' = true) /\
  (no_newjob c = true -> no_newjob c' = true) /\
  (forall P, nj_all P c -> nj_all P c').
Proof.
  intros c s c' s' H.
  induction H as [| c1 s1 c2 s2 c3 s3 Hs Hm [IH1 [IH2 [IH3 [IH4 IH5]]]]].
  - repeat split; auto using incl_refl.
  - repeat split.
    + eapply incl_tran; [exact IH1 | eapply step_bases; exact Hs].
    + eapply incl_tran; [exact IH2 | eapply step_writes_incl; exact Hs].
    + intros H. apply IH3. eapply step_no_ncb; eassumption.
    + intros H. apply IH4. eapply step_no_newjob; eassumption.
    + intros P H. apply IH5. eapply step_nj; eassumption.
Qed.

Lemma head_shape : forall c w args rest,
  head_newjob c = Some (w, args, rest) ->
  incl (cbases rest) (cbases c) /\ incl args (cbases c) /\
  (no_ncb c = true -> no_ncb rest = true) /\
  no_newjob c = false /\
  (forall P, nj_all P c -> P w args /\ nj_all P rest).
Proof.
  induction c; simpl; intros w args rest H; try discriminate.
  - destruct (head_newjob c1) as [[[w' a'] c1'] |] eqn:E; [| discriminate].
    injection H as -> -> <-.
    destruct (IHc1 _ _ _ eq_refl) as [H1 [H2 [H3 [H4 H5]]]]. simpl.
    split; [| split; [| split; [| split]]].
    + intros y Hy. rewrite in_app_iff in *. destruct Hy; [left; apply H1 | right]; assumption.
    + intros y Hy. apply in_or_app. left. apply H2. exact Hy.
    + intros Hn. apply andb_true_iff in Hn as [Hn1 Hn2]. rewrite H3, Hn2 by exact Hn1. reflexivity.
    + rewrite H4. reflexivity.
    + intros Q [Hp1 Hp2]. destruct (H5 Q Hp1) as [Hw Hr]. split; [exact Hw | split; [exact Hr | exact Hp2]].
  - injection H as -> -> <-. simpl.
    split; [intros y Hy; contradiction | split; [apply incl_refl | split; [reflexivity | split; [reflexivity |]]]].
    intros Q Hq. split; [exact Hq | exact I].
Qed.

(* ================================================================= *)
(** * 3. Agreement Outside X *)
(* ================================================================= *)

Lemma aeval_agree : forall X s t a, agree X s t ->
  (forall x, In x (abases a) -> ~ In x X) -> aeval s a = aeval t a.
Proof.
  intros X s t a Ha. induction a; simpl; intros Hx;
    try (rewrite IHa1, IHa2 by (intros y Hy; apply Hx; apply in_or_app; auto); reflexivity).
  - reflexivity.
  - apply Ha. simpl. apply Hx. left. reflexivity.
  - rewrite IHa by (intros y Hy; apply Hx; right; exact Hy).
    apply Ha. simpl. apply Hx. left. reflexivity.
  - rewrite IHa by exact Hx. reflexivity.
Qed.

Lemma beval_agree : forall X s t b, agree X s t ->
  (forall x, In x (bbases b) -> ~ In x X) -> beval s b = beval t b.
Proof.
  intros X s t b Ha. induction b; simpl; intros Hx; try reflexivity;
    try (rewrite (aeval_agree X s t a) by (assumption || (intros y Hy; apply Hx; apply in_or_app; auto));
         rewrite (aeval_agree X s t a0) by (assumption || (intros y Hy; apply Hx; apply in_or_app; auto));
         reflexivity).
  - rewrite IHb by exact Hx. reflexivity.
  - rewrite IHb1, IHb2 by (intros y Hy; apply Hx; apply in_or_app; auto). reflexivity.
  - rewrite IHb1, IHb2 by (intros y Hy; apply Hx; apply in_or_app; auto). reflexivity.
Qed.

Lemma agree_update : forall X s t l n, agree X s t -> agree X (l !-> n ; s) (l !-> n ; t).
Proof.
  intros X s t l n H l' Hl. unfold update. destruct (loc_eqb l' l); [reflexivity | apply H; exact Hl].
Qed.

(* ================================================================= *)
(** * 4. Steps of Code Outside NCBs *)
(* ================================================================= *)

Section Steps.
Variable Ts : list (vertex * cmd).
Variable X : list var.

(** A step of job code (no inline NCB, not touching X) is matched by one
    step of its inlined code, in a state that agrees outside X. *)
Lemma step_sim : forall b s b' s',
  ⟨ b , s ⟩ ↝ ⟨ b' , s' ⟩ -> no_ncb b = true -> avoids X b ->
  forall t d, agree X s t -> inlines Ts b d ->
  exists d' t', ⟨ d , t ⟩ ↝ ⟨ d' , t' ⟩ /\ inlines Ts b' d' /\ agree X s' t'.
Proof.
  intros b s b' s' H. induction H; intros Hn Hx t d Ha Hi; simpl in Hn.
  - inversion Hi; subst. do 2 eexists. split; [apply S_Asgn |]. split; [constructor |].
    rewrite (aeval_agree X s t a Ha) by (intros y Hy; apply Hx; right; exact Hy).
    apply agree_update. exact Ha.
  - inversion Hi; subst. do 2 eexists. split; [apply S_Store |]. split; [constructor |].
    rewrite (aeval_agree X s t i Ha) by (intros y Hy; apply Hx; right; apply in_or_app; left; exact Hy).
    rewrite (aeval_agree X s t e Ha) by (intros y Hy; apply Hx; right; apply in_or_app; right; exact Hy).
    apply agree_update. exact Ha.
  - inversion Hi; subst. apply andb_true_iff in Hn as [Hn1 Hn2].
    match goal with Hd1 : inlines Ts c1 ?x1, Hd2 : inlines Ts c2 ?x2 |- _ =>
      destruct (IHstep Hn1 (fun y Hy => Hx y ltac:(apply in_or_app; left; exact Hy)) t x1 Ha Hd1)
        as [d1' [t' [Hs [Hi' Ha']]]];
      exists (CSeq d1' x2), t'; split; [apply S_Seq1; exact Hs | split; [constructor; assumption | exact Ha']]
    end.
  - inversion Hi; subst.
    match goal with Hd1 : inlines Ts SKIP ?x1, Hd2 : inlines Ts c2 ?x2 |- _ =>
      inversion Hd1; subst; exists x2, t; split; [apply S_SeqSkip | split; assumption]
    end.
  - inversion Hi; subst.
    match goal with Hd1 : inlines Ts c1 ?x1 |- _ =>
      exists x1, t; split; [| split; assumption];
      apply S_IfTrue; rewrite <- (beval_agree X s t b Ha); [assumption |];
      intros y Hy; apply Hx; apply in_or_app; left; exact Hy
    end.
  - inversion Hi; subst.
    match goal with Hd2 : inlines Ts c2 ?x2 |- _ =>
      exists x2, t; split; [| split; assumption];
      apply S_IfFalse; rewrite <- (beval_agree X s t b Ha); [assumption |];
      intros y Hy; apply Hx; apply in_or_app; left; exact Hy
    end.
  - inversion Hi; subst. eexists. exists t. split; [apply S_While |].
    split; [repeat constructor; assumption | exact Ha].
  - discriminate.
Qed.

Lemma multi_sim : forall b s b' s',
  ⟨ b , s ⟩ ↝* ⟨ b' , s' ⟩ -> no_ncb b = true -> avoids X b ->
  forall t d, agree X s t -> inlines Ts b d ->
  exists d' t', ⟨ d , t ⟩ ↝* ⟨ d' , t' ⟩ /\ inlines Ts b' d' /\ agree X s' t'.
Proof.
  intros b s b' s' H.
  induction H as [| c1 s1 c2 s2 c3 s3 Hs Hm IH]; intros Hn Hx t d Ha Hi.
  - exists d, t. split; [apply MS_Refl | split; assumption].
  - destruct (step_sim _ _ _ _ Hs Hn Hx t d Ha Hi) as [d2 [t2 [Hs' [Hi2 Ha2]]]].
    destruct (IH (step_no_ncb _ _ _ _ Hs Hn)
                 (fun y Hy => Hx y (step_bases _ _ _ _ Hs y Hy)) t2 d2 Ha2 Hi2)
      as [d3 [t3 [Hm' [Hi3 Ha3]]]].
    exists d3, t3. split; [eapply MS_Step; eassumption | split; assumption].
Qed.

(** At a newJob, the inlined code runs the child's inlined body and then
    the inlined rest. *)
Lemma head_sim : forall b w args rest d,
  head_newjob b = Some (w, args, rest) -> inlines Ts b d ->
  exists bw dc dr, lookup Ts w = Some bw /\ inlines Ts bw dc /\ inlines Ts rest dr /\
    incl (writes dc) (writes d) /\ incl (writes dr) (writes d) /\
    forall t t2, ⟨ dc , t ⟩ ↝* ⟨ SKIP , t2 ⟩ -> ⟨ d , t ⟩ ↝* ⟨ dr , t2 ⟩.
Proof.
  induction b; simpl; intros w args rest d H Hi; try discriminate.
  - destruct (head_newjob b1) as [[[w' a'] b1'] |] eqn:E; [| discriminate].
    injection H as -> -> <-. inversion Hi; subst.
    match goal with Hd1 : inlines Ts b1 ?x1, Hd2 : inlines Ts b2 ?x2 |- _ =>
      rename x1 into d1; rename x2 into d2; rename Hd1 into Hi1; rename Hd2 into Hi2 end.
    destruct (IHb1 _ _ _ _ eq_refl Hi1) as [bw [dc [dr [Hl [Hc [Hr [Wc [Wr Hrun]]]]]]]].
    exists bw, dc, (CSeq dr d2). repeat split; try assumption.
    + constructor; assumption.
    + intros y Hy. simpl. apply in_or_app. left. apply Wc. exact Hy.
    + intros y Hy. simpl in *. rewrite in_app_iff in *. destruct Hy; [left; apply Wr | right]; assumption.
    + intros t t2 R. apply multi_step_seq1. apply Hrun. exact R.
  - injection H as -> -> <-. inversion Hi; subst.
    match goal with Hl : lookup Ts w = Some ?bb, Hd : inlines Ts ?bb d |- _ =>
      exists bb, d, SKIP end. repeat split; try assumption; try constructor.
    + apply incl_refl.
    + intros y Hy. contradiction.
    + intros t t2 R. exact R.
Qed.

Lemma inlines_no_newjob : forall c d, no_newjob c = true -> inlines Ts c d -> d = c.
Proof.
  intros c d Hn Hi. induction Hi; simpl in *; try reflexivity;
    try (apply andb_true_iff in Hn as [Hn1 Hn2]); f_equal; auto; discriminate.
Qed.

End Steps.

(* ================================================================= *)
(** * 5. The Simulation *)
(* ================================================================= *)

(** No job's subtree writes a variable that the job received by value. *)
Definition args_ro (Ts : list (vertex * cmd)) (w : nat) (args : list var) : Prop :=
  forall bw dw, lookup Ts w = Some bw -> inlines Ts bw dw ->
  forall x, In x args -> ~ In x (writes dw).

Section Sim.
Variable T : task_list.
Variable Ts : list (vertex * cmd).
Variable X : list var.

(** An NCB body ends, from states that agree outside X, in states that
    agree outside X: it initializes its locals before reading them, and
    does not read other NCBs' locals. *)
Definition insensitive (c : cmd) : Prop :=
  forall s t s', agree X s t -> ⟨ c , s ⟩ ↝* ⟨ SKIP , s' ⟩ ->
  exists t', ⟨ c , t ⟩ ↝* ⟨ SKIP , t' ⟩ /\ agree X s' t'.

(** Job code: outside NCBs (no inline NCB, not touching X, by-value
    arguments read-only in the subtree), or an NCB body. *)
Definition code_ok (c : cmd) : Prop :=
  (no_ncb c = true /\ avoids X c /\ nj_all (args_ro Ts) c)
  \/ (no_newjob c = true /\ insensitive c).

Hypothesis Hfind : forall w t b, find_task T w = Some t -> lookup Ts w = Some b -> t_body t = b.
Hypothesis Hcode : forall w t, find_task T w = Some t -> code_ok (t_body t).
Hypothesis Hloc : forall w t, find_task T w = Some t -> incl (t_locals t) X.

(** The invariant between a job about to run, from shared state [g], and
    the inlined program [d] about to run from [t]. *)
Definition sim_inv (j : job) (g t : state) (d : cmd) : Prop :=
  inlines Ts (j_body j) d /\ agree X g t /\ code_ok (j_body j) /\
  forall l, In (base l) (j_frame j) -> ~ In (base l) X ->
    j_lstate j l = t l /\ ~ In (base l) (writes d).

Lemma inv_view : forall j g t d, sim_inv j g t d ->
  agree X (merge (j_frame j) (j_lstate j) g) t.
Proof.
  intros j g t d [_ [Ha [_ Hf]]] l Hl. unfold merge.
  destruct (memb (base l) (j_frame j)) eqn:E.
  - apply memb_In in E. apply (Hf l E Hl).
  - apply Ha. exact Hl.
Qed.

(** After the job's code ran from view [s] to [s'] and the inlined code
    from [t] to [t'], the shared states agree outside X. *)
Lemma inv_after : forall j g t d s' d' t',
  sim_inv j g t d -> agree X s' t' -> ⟨ d , t ⟩ ↝* ⟨ d' , t' ⟩ ->
  agree X (merge (j_frame j) g s') t'.
Proof.
  intros j g t d s' d' t' [_ [Ha [_ Hf]]] Ha' R l Hl. unfold merge.
  destruct (memb (base l) (j_frame j)) eqn:E.
  - apply memb_In in E. destruct (Hf l E Hl) as [_ Hw].
    rewrite (multi_step_unwritten _ _ _ _ l R Hw). apply Ha. exact Hl.
  - apply Ha'. exact Hl.
Qed.

(* BEGIN inline:sim *)
Theorem dfs_sim : forall j g g' kids, dfs T j g g' kids ->
  forall t d, sim_inv j g t d ->
  exists t', ⟨ d , t ⟩ ↝* ⟨ SKIP , t' ⟩ /\ agree X g' t'.
(* END inline:sim *)
Proof.
  intros j g g' kids H.
  induction H as [j g s' R
                 | j g b' s1 tid args rest tk g2 g3 kids1 kids2 R Hh Ht D1 IH1 D2 IH2 Hsw];
    intros t d Hinv.
  - pose proof (inv_view _ _ _ _ Hinv) as Hv.
    pose proof Hinv as [Hi [Ha [Hc Hf]]].
    destruct Hc as [[Hn [Hx Hnj]] | [Hnn Hins]].
    + destruct (multi_sim Ts X _ _ _ _ R Hn Hx t d Hv Hi) as [d' [t' [R' [Hi' Ha']]]].
      inversion Hi'; subst.
      exists t'. split; [exact R' |]. eapply inv_after; eassumption.
    + rewrite (inlines_no_newjob Ts _ _ Hnn Hi) in *.
      destruct (Hins _ _ _ Hv R) as [t' [R' Ha']].
      exists t'. split; [exact R' |]. eapply inv_after; eassumption.
  - pose proof (inv_view _ _ _ _ Hinv) as Hv.
    pose proof Hinv as [Hi [Ha [Hc Hf]]].
    destruct (multi_shape _ _ _ _ R) as [Sb [Sw [Sn [Snn Snj]]]].
    destruct (head_shape _ _ _ _ Hh) as [Hb [Hargs [Hrn [Hnn Hnj]]]].
    destruct Hc as [[Hn [Hx Hnjb]] | [Hnn0 _]];
      [| rewrite (Snn Hnn0) in Hnn; discriminate].
    (* the job's code up to the newJob *)
    destruct (multi_sim Ts X _ _ _ _ R Hn Hx t d Hv Hi) as [d1 [t1 [R1 [Hi1 Ha1]]]].
    destruct (multi_shape _ _ _ _ R1) as [_ [Sw1 _]].
    destruct (head_sim Ts _ _ _ _ _ Hh Hi1) as [bw [dc [dr [Hl [Hic [Hir [Wc [Wr Hrun]]]]]]]].
    pose proof (Hfind _ _ _ Ht Hl) as Eb. subst bw.
    destruct (Hnj _ (Snj _ Hnjb)) as [Hro Hnjr].
    assert (Hg1 : agree X (merge (j_frame j) g s1) t1) by (eapply inv_after; eassumption).
    (* the child and its subtree *)
    destruct (IH1 t1 dc) as [t2 [R2 Ha2]].
    { split; [exact Hic |]. split; [exact Hg1 |]. split; [apply (Hcode _ _ Ht) |].
      intros l Hm Hlx. simpl in Hm. apply in_app_iff in Hm as [Hm | Hm];
        [| exfalso; exact (Hlx (Hloc _ _ Ht _ Hm))].
      split.
      - simpl. unfold restrict. apply memb_In in Hm. rewrite Hm. apply Ha1. exact Hlx.
      - exact (Hro _ _ Hl Hic _ Hm). }
    (* the rest of the job *)
    destruct (IH2 t2 dr) as [t3 [R3 Ha3]].
    { split; [exact Hir |]. split; [exact Ha2 |].
      split; [left; repeat split |].
      - apply Hrn. apply Sn. exact Hn.
      - intros y Hy. apply Hx. apply Sb. apply Hb. exact Hy.
      - exact Hnjr.
      - intros l Hm Hlx. simpl in Hm. destruct (Hf l Hm Hlx) as [_ Hw].
        split.
        + simpl. rewrite (Ha1 l Hlx).
          symmetry. apply (multi_step_unwritten _ _ _ _ l R2).
          intros Hc. apply Hw. apply Sw1. apply Wc. exact Hc.
        + intros Hc. apply Hw. apply Sw1. apply Wr. exact Hc. }
    exists t3. split; [| exact Ha3].
    eapply multi_step_trans; [exact R1 |].
    eapply multi_step_trans; [apply Hrun; exact R2 | exact R3].
Qed.

End Sim.

(* ================================================================= *)
(** * 6. The Job-Generating Program Satisfies the Side Conditions *)
(* ================================================================= *)

Lemma dedup_In : forall x l, In x (dedup l) -> In x l.
Proof.
  intros x l. induction l as [| y l IH]; simpl; [tauto |].
  intros [H | H]; [left; exact H |]. apply filter_In in H as [H _]. right. apply IH. exact H.
Qed.

(** What JobGen passes by value, the subtree does not write. *)
Lemma deps_unwritten : forall fw c x, In x (deps fw c) -> ~ In x (writes c).
Proof.
  intros fw c x H Hw. unfold deps in H. apply dedup_In, filter_In in H as [_ H].
  apply andb_true_iff in H as [H _]. apply negb_true_iff in H. assert (memb x (writes c) = true) by (apply memb_In; exact Hw).
  congruence.
Qed.

Lemma nj_erase : forall P c, nj_all P (erase c).
Proof. intros P c. induction c; simpl; auto. Qed.

Lemma carve_nj : forall Ts r anc v w node sub ts,
  nj_all (args_ro Ts) node -> (forall x y, In (x, y) ts -> nj_all (args_ro Ts) y) ->
  inlines Ts node sub ->
  (forall x y, In (x, y) (snd (carve r anc v w node sub ts)) -> lookup Ts x = Some y) ->
  nj_all (args_ro Ts) (fst (carve r anc v w node sub ts)) /\
  (forall x y, In (x, y) (snd (carve r anc v w node sub ts)) -> nj_all (args_ro Ts) y).
Proof.
  intros Ts r anc v w node sub ts Hn Hts Hi HT. unfold carve in *.
  destruct (Nat.eqb w v); simpl in *; [split; assumption |].
  split.
  - intros bw dw Hl Hd x Hx.
    assert (Hl' : lookup Ts w = Some node) by (apply HT; apply in_or_app; right; left; reflexivity).
    rewrite Hl' in Hl. injection Hl as <-.
    rewrite (inlines_det _ _ _ _ Hd Hi). eapply deps_unwritten. exact Hx.
  - intros x y Hin. apply in_app_iff in Hin as [Hin | [Hin | []]].
    + exact (Hts _ _ Hin).
    + injection Hin as <- <-. exact Hn.
Qed.

(** Every newJob that ReconstructAST produces passes only variables that
    the new job's subtree does not write. *)
Lemma recon_nj : forall r c anc v Ts,
  (forall x y, In (x, y) (snd (recon r anc v c)) -> lookup Ts x = Some y) ->
  nj_all (args_ro Ts) (fst (recon r anc v c)) /\
  (forall x y, In (x, y) (snd (recon r anc v c)) -> nj_all (args_ro Ts) y).
Proof.
  intros r c. induction c as [| w x a | w a i e | w c1 IH1 c2 IH2 | w b c1 IH1 c2 IH2
                  | w b c1 IH1 | w l ps c1 IH1];
    intros anc v Ts HT; simpl in *.
  - split; [exact I | intros x y []].
  - apply carve_nj; try assumption; [exact I | intros ? ? [] | constructor].
  - apply carve_nj; try assumption; [exact I | intros ? ? [] | constructor].
  - destruct (recon r (down anc v w) w c1) as [b1 t1] eqn:E1. destruct (recon r (down anc v w) w c2) as [b2 t2] eqn:E2.
    assert (H1 : forall x y, In (x, y) t1 -> lookup Ts x = Some y)
      by (intros x y Hin; apply HT; apply carve_tasks; apply in_or_app; left; exact Hin).
    assert (H2 : forall x y, In (x, y) t2 -> lookup Ts x = Some y)
      by (intros x y Hin; apply HT; apply carve_tasks; apply in_or_app; right; exact Hin).
    specialize (IH1 (down anc v w) w Ts). specialize (IH2 (down anc v w) w Ts). rewrite E1 in IH1. rewrite E2 in IH2.
    destruct (IH1 H1) as [N1 T1]. destruct (IH2 H2) as [N2 T2].
    apply carve_nj; try assumption.
    + split; assumption.
    + intros x0 y Hin. apply in_app_iff in Hin as [Hin | Hin]; [exact (T1 _ _ Hin) | exact (T2 _ _ Hin)].
    + constructor.
      * replace b1 with (fst (recon r (down anc v w) w c1)) by (rewrite E1; reflexivity).
        apply recon_inlines. rewrite E1. exact H1.
      * replace b2 with (fst (recon r (down anc v w) w c2)) by (rewrite E2; reflexivity).
        apply recon_inlines. rewrite E2. exact H2.
  - destruct (recon r (down anc v w) w c1) as [b1 t1] eqn:E1. destruct (recon r (down anc v w) w c2) as [b2 t2] eqn:E2.
    assert (H1 : forall x y, In (x, y) t1 -> lookup Ts x = Some y)
      by (intros x y Hin; apply HT; apply carve_tasks; apply in_or_app; left; exact Hin).
    assert (H2 : forall x y, In (x, y) t2 -> lookup Ts x = Some y)
      by (intros x y Hin; apply HT; apply carve_tasks; apply in_or_app; right; exact Hin).
    specialize (IH1 (down anc v w) w Ts). specialize (IH2 (down anc v w) w Ts). rewrite E1 in IH1. rewrite E2 in IH2.
    destruct (IH1 H1) as [N1 T1]. destruct (IH2 H2) as [N2 T2].
    apply carve_nj; try assumption.
    + split; assumption.
    + intros x0 y Hin. apply in_app_iff in Hin as [Hin | Hin]; [exact (T1 _ _ Hin) | exact (T2 _ _ Hin)].
    + constructor.
      * replace b1 with (fst (recon r (down anc v w) w c1)) by (rewrite E1; reflexivity).
        apply recon_inlines. rewrite E1. exact H1.
      * replace b2 with (fst (recon r (down anc v w) w c2)) by (rewrite E2; reflexivity).
        apply recon_inlines. rewrite E2. exact H2.
  - destruct (recon r (down anc v w) w c1) as [b1 t1] eqn:E1.
    assert (H1 : forall x y, In (x, y) t1 -> lookup Ts x = Some y)
      by (intros x y Hin; apply HT; apply carve_tasks; exact Hin).
    specialize (IH1 (down anc v w) w Ts). rewrite E1 in IH1. destruct (IH1 H1) as [N1 T1].
    apply carve_nj; try assumption.
    constructor. replace b1 with (fst (recon r (down anc v w) w c1)) by (rewrite E1; reflexivity).
    apply recon_inlines. rewrite E1. exact H1.
  - apply carve_nj; try assumption; [apply nj_erase | intros ? ? [] |].
    constructor. apply inlines_erase.
Qed.

Corollary build_args_ro : forall c,
  NoDup (map fst (snd (build c))) ->
  nj_all (args_ro (snd (build c))) (fst (build c)) /\
  (forall x y, In (x, y) (snd (build c)) -> nj_all (args_ro (snd (build c))) y).
Proof.
  intros c Hnd. apply recon_nj. intros x y Hin. apply lookup_In; assumption.
Qed.

(** The tasks of [to_tasks] are those of the inlining table. *)
Lemma find_map_tasks : forall preds locals L w,
  find_task (map (fun p => {| t_id := fst p; t_body := snd p; t_preds := preds (fst p);
                              t_locals := locals (fst p) |}) L) w =
  option_map (fun b => {| t_id := w; t_body := b; t_preds := preds w; t_locals := locals w |})
             (lookup L w).
Proof.
  intros preds locals L w. induction L as [| [w' b] L IH]; simpl; [reflexivity |].
  destruct (Nat.eqb w' w) eqn:E; [apply Nat.eqb_eq in E; subst; reflexivity | exact IH].
Qed.

Lemma lookup_some_In : forall L w b, lookup L w = Some b -> In w (map fst L).
Proof.
  induction L as [| [w' b'] L IH]; simpl; intros w b H; [discriminate |].
  destruct (Nat.eqb_spec w' w); [left; assumption | right; eapply IH; exact H].
Qed.

Lemma lookup_pair_In : forall (L : list (vertex * cmd)) w b, lookup L w = Some b -> In (w, b) L.
Proof.
  induction L as [| [w' b'] L IH]; simpl; intros w b H; [discriminate |].
  destruct (Nat.eqb_spec w' w); [injection H as <-; subst; left; reflexivity | right; apply IH; exact H].
Qed.

(** (A2) for the code of one task: code outside NCBs that does not touch
    X, or an NCB body that does not depend on the initial values of X. *)
Definition body_ok (X : list var) (b : cmd) : Prop :=
  (no_ncb b = true /\ avoids X b) \/ (no_newjob b = true /\ insensitive X b).

(** Overtake.v — A Job Overtaking Several Jobs (Part C)

    When a waiting job w overtakes jobs o1, ..., ok (in program order),
    the execution runs w before them.  [overtake] shows that this gives
    the same shared state as running o1, ..., ok first, provided
    - w's condition holds for each o_i,
    - the o_i are pairwise unordered (their own conditions hold), as
      SC_DepElim requires, and
    - the conditions are stable (Stability.v): running one of three
      pairwise unordered jobs keeps the condition of the other two.
    Each step swaps w with the next o_i (Def. Valid, as in
    [two_job_comm]); stability re-establishes the remaining conditions in
    the state after o_i. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Jobs.
Require Import Linearization.
Require Import Examples.
Require Import Stability.

Open Scope list_scope.

(* ================================================================= *)
(** * 1. runs_seq: Determinism and Composition *)
(* ================================================================= *)

Lemma runs_seq_det : forall js g g1 g2,
  runs_seq js g g1 -> runs_seq js g g2 -> g1 = g2.
Proof.
  induction js as [| j js IH]; intros g g1 g2 H1 H2.
  - inversion H1; inversion H2; subst. reflexivity.
  - inversion H1 as [| ? ? ? s1 ? R1 T1]; subst.
    inversion H2 as [| ? ? ? s2 ? R2 T2]; subst.
    rewrite (multi_skip_det _ _ _ _ R1 R2) in T1. exact (IH _ _ _ T1 T2).
Qed.

Lemma runs_seq_app : forall l1 l2 g g2,
  runs_seq (l1 ++ l2) g g2 <-> exists g1, runs_seq l1 g g1 /\ runs_seq l2 g1 g2.
Proof.
  induction l1 as [| j l1 IH]; intros l2 g g2; simpl; split.
  - intros H. exists g. split; [constructor | exact H].
  - intros [g1 [H1 H2]]. inversion H1; subst. exact H2.
  - intros H. inversion H as [| ? ? ? s' ? R T]; subst.
    apply IH in T as [g1 [T1 T2]]. exists g1. split; [econstructor; eassumption | exact T2].
  - intros [g1 [H1 H2]]. inversion H1 as [| ? ? ? s' ? R T]; subst.
    econstructor; [exact R |]. apply IH. exists g1. split; assumption.
Qed.

Lemma runs_seq_cons : forall j js g g2,
  runs_seq (j :: js) g g2 <-> exists g1, runs_seq [j] g g1 /\ runs_seq js g1 g2.
Proof. intros. apply (runs_seq_app [j]). Qed.

(* ================================================================= *)
(** * 2. The Abstract Overtaking Lemma *)
(* ================================================================= *)

Section Overtaking.

(** [L]: the jobs considered.  [ok b a s]: b may run before a in shared
    state s (a precedes b in program order). *)
Variable L : list job.
Variable ok : job -> job -> state -> Prop.

Hypothesis Hcomm : forall b a s s1 s2, In a L -> In b L ->
  ok b a s -> runs_seq [b; a] s s1 -> runs_seq [a; b] s s2 -> s1 = s2.

Hypothesis Hstab : forall x a b s s', In x L -> In a L -> In b L ->
  ok a x s -> ok b x s -> ok b a s -> runs_seq [x] s s' -> ok b a s'.

Hypothesis Htot : forall j s, In j L -> exists s', runs_seq [j] s s'.

Lemma pairs_after : forall o os s so, In o L -> incl os L ->
  Forall (fun y => ok y o s) os -> ForallOrdPairs (fun a b => ok b a s) os ->
  runs_seq [o] s so -> ForallOrdPairs (fun a b => ok b a so) os.
Proof.
  intros o os s so Ho. induction os as [| y ys IH]; intros Hin Hf Hp Ro; constructor.
  - inversion Hf as [| ? ? Hy Hys]; subst. inversion Hp as [| ? ? Hyz Hp']; subst.
    rewrite Forall_forall in *. intros z Hz.
    apply (Hstab o y z s so Ho); auto.
    + apply Hin. left. reflexivity.
    + apply Hin. right. exact Hz.
  - inversion Hf; inversion Hp; subst. apply IH; auto.
    intros q Hq. apply Hin. right. exact Hq.
Qed.

Lemma overtake : forall os w s s1 s2,
  incl (w :: os) L ->
  Forall (fun o => ok w o s) os ->
  ForallOrdPairs (fun a b => ok b a s) os ->
  runs_seq (w :: os) s s1 -> runs_seq (os ++ [w]) s s2 -> s1 = s2.
Proof.
  induction os as [| o os IH]; intros w s s1 s2 Hin Hw Hp R1 R2.
  - exact (runs_seq_det _ _ _ _ R1 R2).
  - assert (Hw' : In w L) by (apply Hin; left; reflexivity).
    assert (Ho : In o L) by (apply Hin; right; left; reflexivity).
    assert (Hos : incl (w :: os) L)
      by (intros y [<- | Hy]; apply Hin; [left | right; right]; auto).
    inversion Hw as [| ? ? Hwo Hw2]; subst.
    inversion Hp as [| ? ? Ho_all Hp2]; subst.
    (* w; o; os  =  o; w; os *)
    apply (runs_seq_app [w; o]) in R1 as [t [Rwo Rrest]].
    destruct (Htot o s Ho) as [so Ro].
    destruct (Htot w so Hw') as [u Rw].
    assert (Rou : runs_seq [o; w] s u)
      by (apply (runs_seq_app [o] [w]); exists so; split; assumption).
    rewrite <- (Hcomm _ _ _ _ _ Ho Hw' Hwo Rwo Rou) in Rw.
    (* o; os ++ [w] *)
    apply runs_seq_cons in R2 as [so' [Ro' R2]].
    rewrite (runs_seq_det _ _ _ _ Ro' Ro) in R2.
    apply (IH w so s1 s2 Hos).
    + apply Forall_forall. intros y Hy.
      assert (Hy' : In y L) by (apply Hin; right; right; exact Hy).
      apply (Hstab o y w s so Ho Hy' Hw'); [| exact Hwo | | exact Ro].
      * rewrite Forall_forall in Ho_all. apply Ho_all. exact Hy.
      * rewrite Forall_forall in Hw2. apply Hw2. exact Hy.
    + apply (pairs_after o os s so Ho); [| exact Ho_all | exact Hp2 | exact Ro].
      intros q Hq. apply Hin. right; right; exact Hq.
    + exact (proj2 (runs_seq_cons _ _ _ _) (ex_intro _ t (conj Rw Rrest))).
    + exact R2.
Qed.

End Overtaking.

(* ================================================================= *)
(** * 3. NCB Jobs *)
(* ================================================================= *)

Lemma ncb_total : forall j n s, ncb_job j n -> loop_free (n_body n) = true ->
  exists s', runs_seq [j] s s'.
Proof.
  intros j n s [Hb [Hf Hn]] Hlf.
  set (st := merge (j_frame j) (j_lstate j) s).
  exists (merge (j_frame j) s (exec (n_body n) st)). econstructor; [| constructor].
  rewrite Hb. simpl. rewrite strip_id by exact Hn.
  eapply MS_Step; [apply S_NCB |]. apply exec_correct. exact Hlf.
Qed.

Section NCBOvertaking.

(** The jobs considered run NCBs from the start; [φ b a] is the condition
    under which b may run before a.  Each entry is valid (Def. Valid) and
    the conditions are stable. *)
Variable G : is_global.
Variable L : list job.
Variable nb : job -> ncb.
Variable φ : job -> job -> cond.

Hypothesis Hjob : forall j, In j L -> ncb_job j (nb j) /\ loop_free (n_body (nb j)) = true.
Hypothesis Hvalid : forall a b, In a L -> In b L -> valid_entry G (φ b a) (nb b) (nb a).
Hypothesis Hstable : forall x a b, In x L -> In a L -> In b L ->
  stable3 (nb x) (nb a) (nb b) (φ a x) (φ b x) (φ b a).

Definition holds (b a : job) (s : state) : Prop :=
  cond_eval s (j_lstate b) (j_lstate a) (φ b a) = true.

(** w overtakes os (in program order): if w's conditions for them hold and
    they are pairwise unordered, running w first changes nothing. *)
Theorem ncb_overtake : forall os w s s1 s2,
  incl (w :: os) L ->
  Forall (fun o => holds w o s) os ->
  ForallOrdPairs (fun a b => holds b a s) os ->
  runs_seq (w :: os) s s1 -> runs_seq (os ++ [w]) s s2 -> s1 = s2.
Proof.
  apply (overtake L holds).
  - intros b a s s1 s2 Ha Hb Hφ R1 R2.
    destruct (Hjob a Ha) as [Ja _]. destruct (Hjob b Hb) as [Jb _].
    destruct (Hvalid a b Ha Hb) as [[_ [W2b [W2a _]]] [_ Hs]].
    apply (runs_seq_ncb _ _ _ _ _ Jb) in R1 as [t1 [Rb R1]].
    apply (runs_seq_ncb _ _ _ _ _ Ja) in R1 as [u1 [Ra R1]]. inversion R1; subst.
    apply (runs_seq_ncb _ _ _ _ _ Ja) in R2 as [t2 [Ra' R2]].
    apply (runs_seq_ncb _ _ _ _ _ Jb) in R2 as [u2 [Rb' R2]]. inversion R2; subst.
    exact (sound_comm_cond_shared_eq G _ _ _ W2b W2a Hs _ _ _ _ _ _ _ Rb Ra Ra' Rb' Hφ).
  - intros x a b s s' Hx Ha Hb Hax Hbx Hba R.
    destruct (Hjob x Hx) as [Jx _].
    apply (runs_seq_ncb _ _ _ _ _ Jx) in R as [s'' [Rx Rn]]. inversion Rn; subst.
    exact (Hstable x a b Hx Ha Hb _ _ _ _ _ Rx Hax Hbx Hba).
  - intros j s Hj. destruct (Hjob j Hj) as [J Hlf]. exact (ncb_total _ _ _ J Hlf).
Qed.

End NCBOvertaking.

(** Ex. motivation: any job of f or g may overtake any pairwise unordered
    jobs of f and g whose conditions hold. *)
Corollary mot_overtake :
  forall calc compute calc2 calc3 (isf : job -> bool) os w s s1 s2,
  (forall j, In j (w :: os) -> ncb_job j (mot_ncb calc compute calc2 calc3 (isf j))) ->
  Forall (fun o => holds (fun b a => mot_φ (isf b) (isf a)) w o s) os ->
  ForallOrdPairs (fun a b => holds (fun b a => mot_φ (isf b) (isf a)) b a s) os ->
  runs_seq (w :: os) s s1 -> runs_seq (os ++ [w]) s s2 -> s1 = s2.
Proof.
  intros calc compute calc2 calc3 isf os w s s1 s2 Hj.
  apply (ncb_overtake G_mot (w :: os) (fun j => mot_ncb calc compute calc2 calc3 (isf j))
                      (fun b a => mot_φ (isf b) (isf a))).
  - intros j Hin. split; [exact (Hj j Hin) |]. destruct (isf j); reflexivity.
  - intros a b _ _. apply mot_valid.
  - intros x a b _ _ _. apply mot_stable.
  - apply incl_refl.
Qed.

(** Examples.v -- The paper's examples, mechanized.

    For each example of the paper we give the NCB declarations, the
    shared variables Vars_gl, and each commutativity specification entry,
    and prove the entry valid ([valid_entry]): the pair is well-formed
    (W1, W2, scoping), the condition is well-associated, and the condition
    is sound (Def. Valid, [sound_comm_cond]).

    Conventions (see Language.v and Commutativity.v):
    - [a !! e] reads a[e]; [a <[ e ]> ::= e'] stores a[e] = e'.
    - The paper's [&&], [||], [%] are written [/\], [\/], [mod].
    - In a condition, [Gl x] is the shared variable x, and [Fp x] / [Gp x]
      is the positional alias of the parameter x of the first / second NCB
      of the entry (e.g. the paper's [i'] or [j] is [Gp "i"]).
    - [AFun calc e] is a call calc(e) of a pure function.  The functions
      are section variables, so every result holds for all of them.
    - A local declaration [int x = e;] inside an NCB is an assignment to a
      variable listed in [n_locals].

    The regions between BEGIN/END markers are extracted verbatim into the
    paper's appendix by [extract_examples.py].  This file is ASCII-only. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Lia.
From Stdlib Require Import Logic.FunctionalExtensionality.
Import ListNotations.

Require Import Language.
Require Import Commutativity.

Open Scope string_scope.
Open Scope Z_scope.

Section Examples.

Variables calc compute calc2 calc3 h : Z -> Z.

(* BEGIN example:intro *)
(* Sec. 1:
     commutativity { f, g<i> : (y == 0 || x != i);
                     g<i>, g<i'> : (i != i'); }
     int main(int[] arr, int size, int x) {
       f:{ arr[x] = arr[x] / 2; }
       int y = x;
       for (int i = 0; i < size; i++) { g<i>:{ arr[i] = arr[i] + y; } } } *)
Definition G_intro := globals ["arr"; "size"; "x"; "y"; "i"].

Definition intro_f : ncb := {|
  n_label := "f"; n_params := []; n_inputs := []; n_locals := [];
  n_body := "arr" <[ "x" ]> ::= "arr" !! "x" / 2 |}.

Definition intro_g : ncb := {|
  n_label := "g"; n_params := ["i"]; n_inputs := []; n_locals := [];
  n_body := "arr" <[ "i" ]> ::= "arr" !! "i" + "y" |}.

Theorem intro_fg : valid_entry G_intro (Gl "y" == 0 \/ Gl "x" != Gp "i") intro_f intro_g.
Proof. solve_entry. Qed.

Theorem intro_gg : valid_entry G_intro (Fp "i" != Gp "i") intro_g intro_g.
Proof. solve_entry. Qed.
(* END example:intro *)

(* BEGIN example:overview1 *)
(* Sec. 2, first example:
     commutativity { f<i>, f<j> : (i != j); }
     int main(int[] arr, int size) {
       for (int i = 0; i < size; i++) { f<i>:{ arr[i] = (arr[i] + 1) / 2; } } } *)
Definition G_ov1 := globals ["arr"; "size"; "i"].

Definition ov1_f : ncb := {|
  n_label := "f"; n_params := ["i"]; n_inputs := []; n_locals := [];
  n_body := "arr" <[ "i" ]> ::= ("arr" !! "i" + 1) / 2 |}.

Theorem ov1_ff : valid_entry G_ov1 (Fp "i" != Gp "i") ov1_f ov1_f.
Proof. solve_entry. Qed.
(* END example:overview1 *)

(* BEGIN example:overview2 *)
(* Sec. 2, second example:
     commutativity { f, g<i> : (x <= y || x != i); }
     int main(int[] arr, int size, x, y) {
       f:{ if (x > y) arr[x] = y; }
       x = y;
       for (int i = 0; i < size; i++) { g<i>:{ arr[i] = (arr[i] + 1); } } } *)
Definition G_ov2 := globals ["arr"; "size"; "x"; "y"; "i"].

Definition ov2_f : ncb := {|
  n_label := "f"; n_params := []; n_inputs := []; n_locals := [];
  n_body := IF "x" > "y" THEN "arr" <[ "x" ]> ::= "y" ELSE SKIP END |}.

Definition ov2_g : ncb := {|
  n_label := "g"; n_params := ["i"]; n_inputs := []; n_locals := [];
  n_body := "arr" <[ "i" ]> ::= "arr" !! "i" + 1 |}.

Theorem ov2_fg : valid_entry G_ov2 (Gl "x" <= Gl "y" \/ Gl "x" != Gp "i") ov2_f ov2_g.
Proof. solve_entry. Qed.
(* END example:overview2 *)

(* BEGIN example:multiloop *)
(* Sec. 2, multiple loops:
     commutativity { f<i>, g<j> : (j % 2 != 0);
                     g<i>, g<j> : (i != j);
                     f<i>, f<j> : (i != j); }
     int main(int[] arr, int size) {
       for (int i = 0; i < size; i++) {
         f<i>:{ if (i % 2 == 0) arr[i] = 0; else arr[i] = arr[i] + 1; } }
       for (int i = 0; i < size; i++) { g<i>:{ arr[i] = arr[i] - 1; } } } *)
Definition G_ml := globals ["arr"; "size"; "i"].

Definition ml_f : ncb := {|
  n_label := "f"; n_params := ["i"]; n_inputs := []; n_locals := [];
  n_body := IF "i" mod 2 == 0 THEN "arr" <[ "i" ]> ::= 0
                              ELSE "arr" <[ "i" ]> ::= "arr" !! "i" + 1 END |}.

Definition ml_g : ncb := {|
  n_label := "g"; n_params := ["i"]; n_inputs := []; n_locals := [];
  n_body := "arr" <[ "i" ]> ::= "arr" !! "i" - 1 |}.

Theorem ml_fg : valid_entry G_ml (Gp "i" mod 2 != 0) ml_f ml_g.
Proof. solve_entry. Qed.

Theorem ml_gg : valid_entry G_ml (Fp "i" != Gp "i") ml_g ml_g.
Proof. solve_entry. Qed.

Theorem ml_ff : valid_entry G_ml (Fp "i" != Gp "i") ml_f ml_f.
Proof. solve_entry. Qed.
(* END example:multiloop *)

(* BEGIN example:motivation *)
(* Ex. motivation (Sec. 2):
     commutativity { f<i>, g<j> : i != j || (i == j && arr[i] > 0);
                     f<i>, f<j> : i != j;
                     g<i>, g<j> : i != j; }
     int main(int[] arr, int size) {
       int[] out = new int[size]; int i = 0;
       while (i < size) {
         f<i>:{ int x = calc(i); arr[i] = arr[i] + (x*x); }
         g<i>:{ int t = compute(i);
                if (arr[i] > 0 && t < 0) { arr[i] = arr[i] - 1; out[i] = calc2(t); }
                else { out[i] = calc3(t); } }
         i = i + 1; } } *)
Definition G_mot := globals ["arr"; "size"; "out"; "i"].

Definition mot_f : ncb := {|
  n_label := "f"; n_params := ["i"]; n_inputs := []; n_locals := ["x"];
  n_body := "x" ::= AFun calc "i" ;;
            "arr" <[ "i" ]> ::= "arr" !! "i" + "x" * "x" |}.

Definition mot_g : ncb := {|
  n_label := "g"; n_params := ["i"]; n_inputs := []; n_locals := ["t"];
  n_body := "t" ::= AFun compute "i" ;;
            IF "arr" !! "i" > 0 /\ "t" < 0
            THEN "arr" <[ "i" ]> ::= "arr" !! "i" - 1 ;;
                 "out" <[ "i" ]> ::= AFun calc2 "t"
            ELSE "out" <[ "i" ]> ::= AFun calc3 "t" END |}.

Theorem mot_fg :
  valid_entry G_mot (Fp "i" != Gp "i" \/ (Fp "i" == Gp "i" /\ "arr" !! (Fp "i") > 0))
              mot_f mot_g.
Proof. solve_entry. Qed.

Theorem mot_ff : valid_entry G_mot (Fp "i" != Gp "i") mot_f mot_f.
Proof. solve_entry. Qed.

Theorem mot_gg : valid_entry G_mot (Fp "i" != Gp "i") mot_g mot_g.
Proof. solve_entry. Qed.
(* END example:motivation *)

(* BEGIN example:sec4 *)
(* Sec. 4, NCB syntax example ("a" is a global array):
     int main(int x, int y) {
       f<x>:{ a[x] = a[x] + 1; }
       if (x < y) g<x,y>:{ a[y] = x; } }
   with the entry  f<x>, g<x',y'> : (x != y'). *)
Definition G_s4 := globals ["a"; "x"; "y"].

Definition s4_f : ncb := {|
  n_label := "f"; n_params := ["x"]; n_inputs := []; n_locals := [];
  n_body := "a" <[ "x" ]> ::= "a" !! "x" + 1 |}.

Definition s4_g : ncb := {|
  n_label := "g"; n_params := ["x"; "y"]; n_inputs := []; n_locals := [];
  n_body := "a" <[ "y" ]> ::= "x" |}.

Theorem s4_fg : valid_entry G_s4 (Fp "x" != Gp "y") s4_f s4_g.
Proof. solve_entry. Qed.

(* The earlier version f<x>:{ x = x + 1; }, g<x,y>:{ x = y; } assigns its
   parameters, so it violates (W1). *)
Definition s4_old_f : ncb := {|
  n_label := "f"; n_params := ["x"]; n_inputs := []; n_locals := [];
  n_body := "x" ::= "x" + 1 |}.

Definition s4_old_g : ncb := {|
  n_label := "g"; n_params := ["x"; "y"]; n_inputs := []; n_locals := [];
  n_body := "x" ::= "y" |}.

Example s4_old_not_W1 : ~ W1 s4_old_f s4_old_g.
Proof. intros H. apply (H "x"); simpl; auto. Qed.
(* END example:sec4 *)

(* BEGIN example:scopes *)
(* Fig. scopes (In_f = In_g = empty; u is passed as a parameter):
     int[] a, b;
     for (int i = 0; i < n; i++) {
       int u = h(i);
       f<i,u>:{ int x = u*u; a[i] = x; }
       g<i>:{ int y = i*2; b[i] = y; } }
   with the entry  f<i,u>, g<j> : i != j. *)
Definition G_sc := globals ["a"; "b"; "n"; "i"; "u"].

Definition sc_f : ncb := {|
  n_label := "f"; n_params := ["i"; "u"]; n_inputs := []; n_locals := ["x"];
  n_body := "x" ::= "u" * "u" ;; "a" <[ "i" ]> ::= "x" |}.

Definition sc_g : ncb := {|
  n_label := "g"; n_params := ["i"]; n_inputs := []; n_locals := ["y"];
  n_body := "y" ::= "i" * 2 ;; "b" <[ "i" ]> ::= "y" |}.

Theorem sc_fg : valid_entry G_sc (Fp "i" != Gp "i") sc_f sc_g.
Proof. solve_entry. Qed.

(* The two bodies write different arrays, so they even commute unconditionally. *)
Theorem sc_fg_true : valid_entry G_sc CTrue sc_f sc_g.
Proof. solve_entry. Qed.
(* END example:scopes *)

(* BEGIN example:scopesgen *)
(* Fig. scopes-gen (Apx. in-vars), with In_f = {u} and In_g = {u, t}:
     int[] a, b;
     for (int i = 0; i < n; i++) {
       int u = h(i);
       f<i>:{ int x = u*u; a[i] = x; }
       int t = u + 1;
       g<i>:{ int y = t*2; b[i] = y; } }
   with the entry  f<i>, g<j> : i != j.  Vars_gl excludes u and t. *)
Definition G_scg := globals ["a"; "b"; "n"; "i"].

Definition scg_f : ncb := {|
  n_label := "f"; n_params := ["i"]; n_inputs := ["u"]; n_locals := ["x"];
  n_body := "x" ::= "u" * "u" ;; "a" <[ "i" ]> ::= "x" |}.

Definition scg_g : ncb := {|
  n_label := "g"; n_params := ["i"]; n_inputs := ["u"; "t"]; n_locals := ["y"];
  n_body := "y" ::= "t" * 2 ;; "b" <[ "i" ]> ::= "y" |}.

Theorem scg_fg : valid_entry G_scg (Fp "i" != Gp "i") scg_f scg_g.
Proof. solve_entry. Qed.
(* END example:scopesgen *)

(* BEGIN example:k *)
(* Apx. in-vars, why (W2) is needed:
     { int k; g:{ k = arr[0]; } use(k); }   with   f:{ arr[0] = arr[0] + 1; }
   In the general setting k is in In_g, not in Vars_gl.  Def. Valid then
   accepts the condition true, although the final k depends on the order;
   (W2) rejects g. *)
Definition k_f : ncb := {|
  n_label := "f"; n_params := []; n_inputs := []; n_locals := [];
  n_body := "arr" <[ 0 ]> ::= "arr" !! 0 + 1 |}.

(* k is neither in Vars_gl nor declared in g's body, so g's write to k
   lands in the shared state but is not compared by Def. Valid. *)
Definition k_g : ncb := {|
  n_label := "g"; n_params := []; n_inputs := []; n_locals := [];
  n_body := "k" ::= "arr" !! 0 |}.

Definition G_k := globals ["arr"].

Theorem k_accepted : sound_comm_cond G_k CTrue k_f k_g.
Proof. solve_comm. Qed.

Lemma k_not_W2 : ~ W2 G_k k_g.
Proof. intros H. destruct (H "k") as [Hg | Hl]; simpl in *; auto; discriminate. Qed.

Example k_order_matters :
  exists s1 s2 s1' s2',
    run_ncb k_f empty_state empty_state s1 /\ run_ncb k_g empty_state s1 s2 /\
    run_ncb k_g empty_state empty_state s1' /\ run_ncb k_f empty_state s1' s2' /\
    s2 "k" <> s2' "k".
Proof.
  do 4 eexists.
  split; [apply run_ncb_exec; reflexivity |].
  split; [apply run_ncb_exec; reflexivity |].
  split; [apply run_ncb_exec; reflexivity |].
  split; [apply run_ncb_exec; reflexivity |].
  vm_compute. intros E. discriminate E.
Qed.

(* In the setting of the paper body (In_f = In_g = empty), k counts as a
   shared variable, and Def. Valid correctly rejects true. *)
Definition G_k_body := globals ["arr"; "k"].

Theorem k_rejected : ~ sound_comm_cond G_k_body CTrue k_f k_g.
Proof.
  intros H.
  specialize (H _ _ _ _ _ empty_state empty_state
    (run_ncb_exec k_f empty_state empty_state eq_refl)
    (run_ncb_exec k_g empty_state _ eq_refl)
    (run_ncb_exec k_g empty_state empty_state eq_refl)
    (run_ncb_exec k_f empty_state _ eq_refl) eq_refl (LVar "k") eq_refl).
  vm_compute in H. discriminate.
Qed.
(* END example:k *)

(* BEGIN example:pq *)
(* Apx. model, example illustrating waiting in topological order:
     commutativity { f<rowi>, f<rowj> : rowi != rowj; }
     while (p < pSize) {
       id = pIds[p];
       if (!visited[id]) {
         visited[id] = true; row = p; int q = 0;
         f<row>:{ while (q < 99 && !pqFlag[row][q]) {
                    q = q+1; if (q < 100) sum = sum + pValue[row]; } } }
       p = p + 1; }
   The 2-D array pqFlag[row][q] is pqFlag[row*100 + q]. *)
Definition pq_guard : bexp := "q" < 99 /\ "pqFlag" !! ("row" * 100 + "q") == 0.

Definition pq_body : cmd :=
  "q" ::= "q" + 1 ;;
  IF "q" < 100 THEN "sum" ::= "sum" + "pValue" !! "row" ELSE SKIP END.

Definition pq_loop : cmd := WHILE pq_guard DO pq_body END.

(* As written, q is declared outside f, so (In_f = empty) it is shared. *)
Definition G_pq :=
  globals ["visited"; "pqFlag"; "pValue"; "pSize"; "pIds"; "p"; "id"; "row"; "q"; "sum"].

Definition pq_f : ncb := {|
  n_label := "f"; n_params := ["row"]; n_inputs := []; n_locals := [];
  n_body := pq_loop |}.

Lemma pq_wf : wf_pair G_pq pq_f pq_f.
Proof. apply wf_pairb_sound. reflexivity. Qed.

(* The entry is not sound: the second instance continues from the first
   one's final q.  Rows 1 and 2, with flags pqFlag[1][1] = pqFlag[2][0] =
   pqFlag[2][2] = 1 and all other flags 0, end with sum = 110 in one
   order and sum = 10 in the other. *)
Definition pq_s0 : state :=
  (LElem "pqFlag" 101 !-> 1 ; LElem "pqFlag" 200 !-> 1 ; LElem "pqFlag" 202 !-> 1 ;
   LElem "pValue" 1 !-> 10 ; LElem "pValue" 2 !-> 100 ; empty_state).

Definition pq_r (sl sg : state) : state :=
  merge (frame pq_f) sg (run_res 1000 (n_body pq_f) (merge (frame pq_f) sl sg)).

Definition pq_sf : state := ("row" !-> 1 ; empty_state).
Definition pq_sg : state := ("row" !-> 2 ; empty_state).

Theorem pq_unsound : ~ sound_comm_cond G_pq (Fp "row" != Gp "row") pq_f pq_f.
Proof.
  intros H.
  pose proof (run_ncb_run 1000 pq_f pq_sf pq_s0 ltac:(vm_compute; reflexivity)) as R1.
  pose proof (run_ncb_run 1000 pq_f pq_sg (pq_r pq_sf pq_s0)
                          ltac:(vm_compute; reflexivity)) as R2.
  pose proof (run_ncb_run 1000 pq_f pq_sg pq_s0 ltac:(vm_compute; reflexivity)) as R3.
  pose proof (run_ncb_run 1000 pq_f pq_sf (pq_r pq_sg pq_s0)
                          ltac:(vm_compute; reflexivity)) as R4.
  change (run_ncb pq_f pq_sf pq_s0 (pq_r pq_sf pq_s0)) in R1.
  change (run_ncb pq_f pq_sg pq_s0 (pq_r pq_sg pq_s0)) in R3.
  specialize (H _ _ _ _ _ _ _ R1 R2 R3 R4 eq_refl (LVar "sum") eq_refl).
  vm_compute in H. discriminate H.
Qed.

(* Fix: declare q inside f (int q = 0; as the first statement of f).
   Then each instance adds k * pValue[row] to sum, where k depends only on
   row and pqFlag, and the instances commute for all rows. *)
Definition pq_fix_f : ncb := {|
  n_label := "f"; n_params := ["row"]; n_inputs := []; n_locals := ["q"];
  n_body := "q" ::= 0 ;; pq_loop |}.

Definition G_pq_fix :=
  globals ["visited"; "pqFlag"; "pValue"; "pSize"; "pIds"; "p"; "id"; "row"; "sum"].

(* Number of loop iterations from q, with fuel n. *)
Fixpoint pq_count (n : nat) (flag : Z -> Z) (row q : Z) : Z :=
  match n with
  | O => 0
  | S m => if (q <? 99) && (flag (row * 100 + q) =? 0)
           then 1 + pq_count m flag row (q + 1) else 0
  end.

Lemma pq_loop_spec : forall n (s s' : state),
  (Z.to_nat (99 - s "q") < n)%nat ->
  multi_step pq_loop s SKIP s' ->
  s' "sum" = s "sum" + pq_count n (fun i => s (LElem "pqFlag" i)) (s "row") (s "q")
                       * s (LElem "pValue" (s "row")) /\
  (forall l, l <> LVar "q" -> l <> LVar "sum" -> s' l = s l).
Proof.
  induction n as [| m IH]; intros s s' Hn R; [lia |].
  apply while_inv in R as [[Hb ->] | [Hb [s1 [R1 R2]]]].
  - simpl. simpl in Hb. rewrite Hb. split; [lia | reflexivity].
  - apply run_loop_free in R1; [| reflexivity]. subst s1.
    simpl in Hb. apply andb_true_iff in Hb as [Hq Hf].
    apply Z.ltb_lt in Hq.
    assert (Hlt : (s "q" + 1 <? 100) = true) by (apply Z.ltb_lt; lia).
    simpl in R2. rewrite update_same, Hlt in R2.
    apply IH in R2 as [Hsum Hrest].
    2: { unfold update; cbn -[Z.sub Z.add Z.to_nat]. lia. }
    unfold update in Hsum, Hrest; simpl in Hsum, Hrest.
    split.
    + rewrite Hsum. cbn [pq_count]. rewrite Hf, (proj2 (Z.ltb_lt _ _) Hq).
      cbn [andb]. ring.
    + intros l Hl1 Hl2. rewrite Hrest by assumption.
      apply loc_eqb_neq in Hl1, Hl2. rewrite Hl1, Hl2. reflexivity.
Qed.

Definition pq_K (sl sg : state) : Z :=
  pq_count 100 (fun i => sg (LElem "pqFlag" i)) (sl "row") 0.

Lemma pq_fix_run : forall sl sg sg', run_ncb pq_fix_f sl sg sg' ->
  sg' "sum" = sg "sum" + pq_K sl sg * sg (LElem "pValue" (sl "row")) /\
  (forall l, l <> LVar "sum" -> sg' l = sg l).
Proof.
  intros sl sg sg' [s' [R ->]]. apply ncb_reduces in R. simpl in R.
  apply seq_inv in R as [s1 [R1 R2]]. apply asgn_reduces_to in R1. subst s1.
  apply pq_loop_spec with (n := 100%nat) in R2 as [Hsum Hrest];
    [| unfold update; simpl; lia].
  split.
  - unfold merge at 1. simpl. rewrite Hsum. reflexivity.
  - intros l Hl. unfold merge at 1.
    destruct (memb (base l) (frame pq_fix_f)) eqn:E; [reflexivity |].
    rewrite Hrest; [| intros ->; discriminate E | exact Hl].
    unfold update, merge. rewrite E.
    destruct (loc_eqb l (LVar "q")) eqn:Eq; [| reflexivity].
    apply loc_eqb_eq in Eq. subst. discriminate E.
Qed.

Lemma pq_K_frame : forall sl sa sb,
  (forall i, sa (LElem "pqFlag" i) = sb (LElem "pqFlag" i)) -> pq_K sl sa = pq_K sl sb.
Proof.
  intros sl sa sb H. unfold pq_K. f_equal. apply functional_extensionality. exact H.
Qed.

Theorem pq_fix_true : valid_entry G_pq_fix CTrue pq_fix_f pq_fix_f.
Proof.
  split; [apply wf_pairb_sound; reflexivity |]. split; [exact I |].
  intros s0 s1 s1' s2 s2' sf sg R1 R2 R3 R4 _.
  apply pq_fix_run in R1 as [S1 F1], R2 as [S2 F2], R3 as [S3 F3], R4 as [S4 F4].
  intros l _. destruct (loc_eqb l (LVar "sum")) eqn:E.
  - apply loc_eqb_eq in E. subst l.
    rewrite S2, S1, S4, S3.
    rewrite (pq_K_frame sg s1 s0) by (intros i; apply F1; discriminate).
    rewrite (pq_K_frame sf s1' s0) by (intros i; apply F3; discriminate).
    rewrite (F1 (LElem "pValue" (sg "row"))) by discriminate.
    rewrite (F3 (LElem "pValue" (sf "row"))) by discriminate.
    ring.
  - apply loc_eqb_neq in E. rewrite F2, F1, F4, F3 by exact E. reflexivity.
Qed.

Theorem pq_fix : valid_entry G_pq_fix (Fp "row" != Gp "row") pq_fix_f pq_fix_f.
Proof.
  destruct pq_fix_true as [Hwf [_ Hs]].
  split; [exact Hwf |]. split; [apply cond_okb_sound; reflexivity |].
  apply sound_true_weaken. exact Hs.
Qed.
(* END example:pq *)

End Examples.

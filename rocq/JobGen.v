(** JobGen.v -- ReconstructAST, the job-generating program, and faithfulness.

    Sec. 5 (3) and Apx. Job-Gen: buildJobGenProg turns the parallelization
    graph into tasks.  For each vertex, ReconstructAST rebuilds the
    vertex's part of the AST, and every subtree that belongs to another
    vertex is replaced by a newJob statement for that vertex's task.

    Model:
    - The parallelization graph is given as an annotation of the AST:
      every statement node carries the vertex it belongs to ([tcmd]).
      Vertex 0 is the Init task.  A vertex may own several statements
      (a merged Seq vertex owns a sequence node and its children).
    - NCBs stay single vertices: ReconstructAST does not descend into an
      NCB body (the PDG_C keeps NCBs as single nodes).
    - Task ids are vertex ids.  Well-formedness of the graph (each vertex's
      statements form one region of the AST) is that no vertex is carved
      out twice: [NoDup] of the generated task ids.

    Main result ([faithful], Lemma faithful-outline in Apx. correctness):
    inlining every newJob of the job-generating program yields exactly the
    original program (the annotation erased).  Since the NCB wrappers are
    kept in the task bodies, this is syntactic equality, not only equality
    up to the NCB label-stripping reduction.

    The regions between BEGIN/END markers are extracted into the paper's
    appendix by [extract_examples.py].  This file is ASCII-only. *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lists.List.
Import ListNotations.

Require Import Language.
Require Import Commutativity.
Require Import Jobs.
Require Import Examples.

Open Scope string_scope.
Open Scope list_scope.

(* ================================================================= *)
(** * 1. Annotated ASTs *)
(* ================================================================= *)

(* BEGIN jobgen:defs *)
Notation vertex := nat.

(* The program AST, each node annotated with its parallelization-graph vertex. *)
Inductive tcmd : Type :=
  | TSkip  : tcmd
  | TAsgn  : vertex -> var -> aexp -> tcmd
  | TStore : vertex -> var -> aexp -> aexp -> tcmd
  | TSeq   : vertex -> tcmd -> tcmd -> tcmd
  | TIf    : vertex -> bexp -> tcmd -> tcmd -> tcmd
  | TWhile : vertex -> bexp -> tcmd -> tcmd
  | TNCB   : vertex -> ncb_label -> list var -> tcmd -> tcmd.

(* The original program. *)
Fixpoint erase (c : tcmd) : cmd :=
  match c with
  | TSkip => SKIP
  | TAsgn _ x a => x ::= a
  | TStore _ a i e => CStore a i e
  | TSeq _ c1 c2 => erase c1 ;; erase c2
  | TIf _ b c1 c2 => CIf b (erase c1) (erase c2)
  | TWhile _ b c1 => CWhile b (erase c1)
  | TNCB _ l ps c1 => CNCB l ps (erase c1)
  end.

(* GetDataDependences: the arguments passed by value to a new job, given
   the carved subtree (with its descendants).  For an NCB these are its
   parameters; otherwise the scalar variables it reads (arrays are shared
   memory and are not copied).  Two kinds of variable are not passed:
   - a variable that the subtree writes: it stays shared, so the writes are
     seen by the code that runs after the subtree, as in the sequential
     program.  Hence no job, nor any of its descendants, writes a variable
     it received by value.
   - a variable that a task other than the spawner and its ancestors writes
     ([fw], see [owrites]).  A copy is taken when the job is forked, and
     such a task (e.g. an earlier sibling) may not have run yet; the job
     instead waits for it and reads the shared variable.  Ancestors are
     harmless: what the spawner does not write, it received by value
     itself.  As in the implementation, a job is thus passed only the
     variables that flow to it from its spawner (SendDep). *)
Fixpoint reads_a (a : aexp) : list var :=
  match a with
  | ANum _ => []
  | AVar x => [x]
  | AArr _ e | AFun _ e => reads_a e
  | APlus a1 a2 | AMinus a1 a2 | AMult a1 a2 | ADiv a1 a2 | AMod a1 a2 =>
      reads_a a1 ++ reads_a a2
  end.

Fixpoint reads_b (b : bexp) : list var :=
  match b with
  | BTrue | BFalse => []
  | BEq a1 a2 | BLe a1 a2 | BLt a1 a2 => reads_a a1 ++ reads_a a2
  | BNot b1 => reads_b b1
  | BAnd b1 b2 | BOr b1 b2 => reads_b b1 ++ reads_b b2
  end.

Fixpoint reads (c : cmd) : list var :=
  match c with
  | CSkip => []
  | CAsgn _ a => reads_a a
  | CStore _ i e => reads_a i ++ reads_a e
  | CSeq c1 c2 => reads c1 ++ reads c2
  | CIf b c1 c2 => reads_b b ++ reads c1 ++ reads c2
  | CWhile b c1 => reads_b b ++ reads c1
  | CNCB _ ps _ => ps
  | CNewJob _ args => args
  end.

(* Remove duplicates, keeping first occurrences. *)
Fixpoint dedup (xs : list var) : list var :=
  match xs with
  | [] => []
  | x :: xs' => x :: filter (fun y => negb (String.eqb y x)) (dedup xs')
  end.

Definition deps (fw : list var) (c : cmd) : list var :=
  dedup (filter (fun x => negb (memb x (writes c)) && negb (memb x fw)) (reads c)).

(* The variables written by the nodes of the vertices not in [keep]. *)
Fixpoint owrites (keep : list vertex) (c : tcmd) : list var :=
  match c with
  | TSkip => []
  | TAsgn w x _ => if existsb (Nat.eqb w) keep then [] else [x]
  | TStore w a _ _ => if existsb (Nat.eqb w) keep then [] else [a]
  | TSeq _ c1 c2 | TIf _ _ c1 c2 => owrites keep c1 ++ owrites keep c2
  | TWhile _ _ c1 => owrites keep c1
  | TNCB w _ _ c1 => if existsb (Nat.eqb w) keep then [] else writes (erase c1)
  end.
(* END jobgen:defs *)

(* ================================================================= *)
(** * 2. ReconstructAST and buildJobGenProg *)
(* ================================================================= *)

(* BEGIN jobgen:recon *)
Section Recon.

(* The whole program, for the variables that other tasks write. *)
Variable root : tcmd.

(* [recon anc v c = (body, tasks)]: the code of [c] as seen from a task of
   vertex [v], whose ancestors (with [v] itself) are [anc].  A node of
   another vertex [w] is carved out: it becomes newJob(w, deps), where deps
   are computed on the original subtree [sub], and the task (w, its
   reconstruction) is added. *)
Definition carve (anc : list vertex) (v w : vertex) (node sub : cmd)
                 (ts : list (vertex * cmd)) : cmd * list (vertex * cmd) :=
  if Nat.eqb w v then (node, ts)
  else (CNewJob w (deps (owrites anc root) sub), ts ++ [(w, node)]).

(* The ancestors seen from a node of vertex [w]. *)
Definition down (anc : list vertex) (v w : vertex) : list vertex :=
  if Nat.eqb w v then anc else w :: anc.

Fixpoint recon (anc : list vertex) (v : vertex) (c : tcmd)
  : cmd * list (vertex * cmd) :=
  match c with
  | TSkip => (SKIP, [])
  | TAsgn w x a => carve anc v w (x ::= a) (x ::= a) []
  | TStore w a i e => carve anc v w (CStore a i e) (CStore a i e) []
  | TSeq w c1 c2 =>
      let (b1, t1) := recon (down anc v w) w c1 in
      let (b2, t2) := recon (down anc v w) w c2 in
      carve anc v w (b1 ;; b2) (erase c1 ;; erase c2) (t1 ++ t2)
  | TIf w b c1 c2 =>
      let (b1, t1) := recon (down anc v w) w c1 in
      let (b2, t2) := recon (down anc v w) w c2 in
      carve anc v w (CIf b b1 b2) (CIf b (erase c1) (erase c2)) (t1 ++ t2)
  | TWhile w b c1 =>
      let (b1, t1) := recon (down anc v w) w c1 in
      carve anc v w (CWhile b b1) (CWhile b (erase c1)) t1
  | TNCB w l ps c1 =>
      carve anc v w (CNCB l ps (erase c1)) (CNCB l ps (erase c1)) []
  end.

End Recon.

(* buildJobGenProg: the Init task's body and the other tasks. *)
Definition build (c : tcmd) : cmd * list (vertex * cmd) := recon c [0%nat] 0 c.

(* The tasks for the execution model (Jobs.v), given the spawning DAG's
   predecessor relation. *)
Definition to_tasks (preds : vertex -> list vertex) (locals : vertex -> list var)
                    (c : tcmd) : task_list :=
  map (fun p => {| t_id := fst p; t_body := snd p; t_preds := preds (fst p);
                   t_locals := locals (fst p) |})
      ((0%nat, fst (build c)) :: snd (build c)).
(* END jobgen:recon *)

(* ================================================================= *)
(** * 3. Inlining and Faithfulness *)
(* ================================================================= *)

(* BEGIN jobgen:inline *)
Fixpoint lookup (T : list (vertex * cmd)) (w : vertex) : option cmd :=
  match T with
  | [] => None
  | (w', b) :: T' => if Nat.eqb w' w then Some b else lookup T' w
  end.

(* [inlines T b d]: inlining every newJob(w, _) in [b] by the body of task
   [w] in [T], recursively, yields [d]. *)
Inductive inlines (T : list (vertex * cmd)) : cmd -> cmd -> Prop :=
  | IN_Skip : inlines T SKIP SKIP
  | IN_Asgn : forall x a, inlines T (x ::= a) (x ::= a)
  | IN_Store : forall a i e, inlines T (CStore a i e) (CStore a i e)
  | IN_Seq : forall c1 c2 d1 d2,
      inlines T c1 d1 -> inlines T c2 d2 -> inlines T (c1 ;; c2) (d1 ;; d2)
  | IN_If : forall b c1 c2 d1 d2,
      inlines T c1 d1 -> inlines T c2 d2 -> inlines T (CIf b c1 c2) (CIf b d1 d2)
  | IN_While : forall b c d, inlines T c d -> inlines T (CWhile b c) (CWhile b d)
  | IN_NCB : forall l ps c d, inlines T c d -> inlines T (CNCB l ps c) (CNCB l ps d)
  | IN_NewJob : forall w args b d,
      lookup T w = Some b -> inlines T b d -> inlines T (CNewJob w args) d.

(* END jobgen:inline *)

(** A program without newJob inlines to itself. *)
Lemma inlines_erase : forall T c, inlines T (erase c) (erase c).
Proof.
  intros T c. induction c; simpl; constructor; assumption.
Qed.

Lemma lookup_In : forall T w b,
  NoDup (map fst T) -> In (w, b) T -> lookup T w = Some b.
Proof.
  induction T as [| [w' b'] T IH]; simpl; intros w b Hnd Hin; [contradiction |].
  inversion Hnd as [| ? ? Hnotin Hnd']; subst.
  destruct Hin as [Heq | Hin].
  - injection Heq as -> ->. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec w' w) as [-> | Hne].
    + exfalso. apply Hnotin. apply in_map_iff. exists (w, b). split; [reflexivity | exact Hin].
    + apply IH; assumption.
Qed.

Lemma carve_inlines : forall T r anc v w node sub ts d,
  (forall x y, In (x, y) (snd (carve r anc v w node sub ts)) -> lookup T x = Some y) ->
  inlines T node d ->
  inlines T (fst (carve r anc v w node sub ts)) d.
Proof.
  intros T r anc v w node sub ts d HT Hn. unfold carve in *.
  destruct (Nat.eqb w v); simpl in *; [exact Hn |].
  apply IN_NewJob with node; [| exact Hn].
  apply HT. apply in_or_app. right. left. reflexivity.
Qed.

Lemma carve_tasks : forall r anc v w node sub ts x y,
  In (x, y) ts -> In (x, y) (snd (carve r anc v w node sub ts)).
Proof.
  intros r anc v w node sub ts x y H. unfold carve. destruct (Nat.eqb w v); simpl;
    [exact H | apply in_or_app; left; exact H].
Qed.

(** The general statement: from any vertex, the reconstruction of [c]
    inlines to [erase c] in any task table that contains its tasks. *)
Lemma recon_inlines : forall r c anc v T,
  (forall x y, In (x, y) (snd (recon r anc v c)) -> lookup T x = Some y) ->
  inlines T (fst (recon r anc v c)) (erase c).
Proof.
  intros r c. induction c as [| w x a | w a i e | w c1 IH1 c2 IH2 | w b c1 IH1 c2 IH2
                  | w b c1 IH1 | w l ps c1 IH1];
    intros anc v T HT; simpl in *.
  - constructor.
  - apply carve_inlines; [exact HT | constructor].
  - apply carve_inlines; [exact HT | constructor].
  - destruct (recon r (down anc v w) w c1) as [b1 t1] eqn:E1. destruct (recon r (down anc v w) w c2) as [b2 t2] eqn:E2.
    apply carve_inlines; [exact HT |]. constructor.
    + replace b1 with (fst (recon r (down anc v w) w c1)) by (rewrite E1; reflexivity).
      apply IH1. intros x y Hin. apply HT. apply carve_tasks.
      rewrite E1 in Hin. apply in_or_app. left. exact Hin.
    + replace b2 with (fst (recon r (down anc v w) w c2)) by (rewrite E2; reflexivity).
      apply IH2. intros x y Hin. apply HT. apply carve_tasks.
      rewrite E2 in Hin. apply in_or_app. right. exact Hin.
  - destruct (recon r (down anc v w) w c1) as [b1 t1] eqn:E1. destruct (recon r (down anc v w) w c2) as [b2 t2] eqn:E2.
    apply carve_inlines; [exact HT |]. constructor.
    + replace b1 with (fst (recon r (down anc v w) w c1)) by (rewrite E1; reflexivity).
      apply IH1. intros x y Hin. apply HT. apply carve_tasks.
      rewrite E1 in Hin. apply in_or_app. left. exact Hin.
    + replace b2 with (fst (recon r (down anc v w) w c2)) by (rewrite E2; reflexivity).
      apply IH2. intros x y Hin. apply HT. apply carve_tasks.
      rewrite E2 in Hin. apply in_or_app. right. exact Hin.
  - destruct (recon r (down anc v w) w c1) as [b1 t1] eqn:E1.
    apply carve_inlines; [exact HT |]. constructor.
    replace b1 with (fst (recon r (down anc v w) w c1)) by (rewrite E1; reflexivity).
    apply IH1. intros x y Hin. apply HT. apply carve_tasks.
    rewrite E1 in Hin. exact Hin.
  - apply carve_inlines; [exact HT |]. constructor. apply inlines_erase.
Qed.

(* BEGIN jobgen:faithful *)
(* Faithfulness: if no vertex is carved out twice, inlining the
   job-generating program gives back the original program. *)
Theorem faithful : forall c,
  NoDup (map fst (snd (build c))) ->
  inlines (snd (build c)) (fst (build c)) (erase c).
Proof.
  intros c Hnd. apply recon_inlines. intros x y Hin. apply lookup_In; assumption.
Qed.
(* END jobgen:faithful *)

(** Inlining is a function: the inlined program is unique. *)
Lemma inlines_det : forall T b d1 d2, inlines T b d1 -> inlines T b d2 -> d1 = d2.
Proof.
  intros T b d1 d2 H1. revert d2.
  induction H1; intros d' H2; inversion H2; subst; try reflexivity;
    try (f_equal; auto).
  - rewrite H in H4. injection H4 as <-. auto.
Qed.

(** Hence the inlined program is the original one, and has the same
    reduction semantics. *)
Corollary faithful_unique : forall c d,
  NoDup (map fst (snd (build c))) ->
  inlines (snd (build c)) (fst (build c)) d -> d = erase c.
Proof.
  intros c d Hnd H. eapply inlines_det; [exact H | apply faithful; exact Hnd].
Qed.

(** NoDup on vertex lists, decided by computation. *)
Fixpoint nodupb (xs : list nat) : bool :=
  match xs with
  | [] => true
  | x :: xs' => negb (existsb (Nat.eqb x) xs') && nodupb xs'
  end.

Lemma nodupb_sound : forall xs, nodupb xs = true -> NoDup xs.
Proof.
  induction xs as [| x xs IH]; simpl; intros H; constructor.
  - apply andb_true_iff in H as [H _]. apply negb_true_iff in H.
    intros Hin. assert (existsb (Nat.eqb x) xs = true) as E.
    { apply existsb_exists. exists x. split; [exact Hin | apply Nat.eqb_refl]. }
    rewrite E in H. discriminate.
  - apply andb_true_iff in H as [_ H]. apply IH. exact H.
Qed.

(* ================================================================= *)
(** * 4. Example: the Running Example (Ex. motivation, Fig. jobgenprog) *)
(* ================================================================= *)

Section Motivation.

Variables calc compute calc2 calc3 : Z -> Z.

(* BEGIN jobgen:example *)
(* Ex. motivation, annotated with the parallelization graph: the
   declarations are in the Init vertex 0, the loop (with i = i + 1) in
   vertex 1, and the NCBs f and g in vertices 2 and 3.  The NCB bodies
   are those of Examples.v. *)
Fixpoint tag (v : vertex) (c : cmd) : tcmd :=
  match c with
  | CAsgn x a => TAsgn v x a
  | CStore a i e => TStore v a i e
  | CSeq c1 c2 => TSeq v (tag v c1) (tag v c2)
  | CIf b c1 c2 => TIf v b (tag v c1) (tag v c2)
  | CWhile b c1 => TWhile v b (tag v c1)
  | CNCB l ps c1 => TNCB v l ps (tag v c1)
  | _ => TSkip
  end.

Definition mot_ast : tcmd :=
  TSeq 0 (TAsgn 0 "i" 0%Z)
    (TWhile 1 ("i" < "size")
       (TSeq 1 (TNCB 2 "f" ["i"] (tag 2 (n_body (mot_f calc))))
       (TSeq 1 (TNCB 3 "g" ["i"] (tag 3 (n_body (mot_g compute calc2 calc3))))
               (TAsgn 1 "i" ("i" + 1)%ncb)))).

(* The generated tasks, as in Fig. jobgenprog: Init spawns Task1 (the
   loop), which spawns one job of Task2 (f) and one of Task3 (g) per
   iteration, passing i.  The loop writes i, so Init does not pass it: the
   loop's i stays shared, and only the NCBs get a copy. *)
Example mot_build :
  build mot_ast =
  ("i" ::= 0%Z ;; CNewJob 1 ["size"],
   [ (2%nat, ncb_cmd (mot_f calc));
     (3%nat, ncb_cmd (mot_g compute calc2 calc3));
     (1%nat, WHILE "i" < "size" DO
               CNewJob 2 ["i"] ;; CNewJob 3 ["i"] ;; "i" ::= "i" + 1
             END) ]).
Proof. reflexivity. Qed.

Theorem mot_faithful :
  inlines (snd (build mot_ast)) (fst (build mot_ast)) (erase mot_ast).
Proof. apply faithful. apply nodupb_sound. reflexivity. Qed.
(* END jobgen:example *)

(* The inlined program is the running example, with the NCB declarations
   of Examples.v. *)
Example mot_erase :
  erase mot_ast =
  ("i" ::= 0%Z ;;
   WHILE "i" < "size" DO
     ncb_cmd (mot_f calc) ;; ncb_cmd (mot_g compute calc2 calc3) ;; "i" ::= "i" + 1
   END).
Proof. reflexivity. Qed.

(** The Init job's newJob is executed by the scheduler's ForkTask rule. *)
Definition mot_locals (v : vertex) : list var :=
  match v with 2%nat => ["x"] | 3%nat => ["t"] | _ => [] end.

Example mot_fork : forall s_gl,
  exists e cfg',
  config_step {| sp_cond := fun _ _ => None; sp_dep := fun _ _ => true; sp_later := fun _ => [] |}
    {| c_running := [{| j_jid := 0%nat; j_tid := 0%nat; j_frame := [];
                        j_lstate := s_gl; j_body := CNewJob 1 ["size"] |}];
       c_waiting := []; c_gstate := s_gl;
       c_tasks := to_tasks (fun _ => []) mot_locals mot_ast; c_next := 1%nat;
       c_over := fun _ => [] |}
    e cfg'.
Proof.
  intros s_gl. do 2 eexists.
  eapply (SC_ForkTask _ [] _ []); reflexivity.
Qed.

End Motivation.

(* ================================================================= *)
(** * 5. Example: Fig. reconstruct-ex *)
(* ================================================================= *)

(* BEGIN jobgen:figex *)
(* Fig. reconstruct-ex: a vertex owns n3..n6, and the subtree n7 belongs
   to another vertex, so n7 becomes a newJob in Task_i.  It reads y and z
   but writes z, so only y is passed by value. *)
Definition fig_ast : tcmd :=
  TSeq 1 (TIf 1 ("x" < 0%Z) (TAsgn 1 "y" 1%Z) (TAsgn 1 "y" 2%Z))
         (TSeq 2 (TAsgn 2 "z" ("y" + 1)%ncb) (TAsgn 2 "w" "z")).

Example fig_recon :
  recon fig_ast [1%nat] 1 fig_ast =
  (IF "x" < 0%Z THEN "y" ::= 1%Z ELSE "y" ::= 2%Z END ;; CNewJob 2 ["y"],
   [(2%nat, "z" ::= "y" + 1 ;; "w" ::= "z")]).
Proof. reflexivity. Qed.
(* END jobgen:figex *)

(* An earlier sibling writes x: x = 0 (Init); x = 1 (vertex 1); y = x
   (vertex 2).  Task 2 is forked by Init before task 1 runs, so a copy of
   x would hold 0, while the sequential program gives y = 1.  x is
   therefore not passed: task 2 waits for task 1 and reads the shared x. *)
Definition sib_ast : tcmd :=
  TSeq 0 (TAsgn 0 "x" 0%Z) (TSeq 0 (TAsgn 1 "x" 1%Z) (TAsgn 2 "y" "x")).

Example sib_build :
  build sib_ast =
  ("x" ::= 0%Z ;; CNewJob 1 [] ;; CNewJob 2 [], [(1%nat, "x" ::= 1%Z); (2%nat, "y" ::= "x")]).
Proof. reflexivity. Qed.

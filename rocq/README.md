# Rocq mechanization

Mechanization of the correctness proof of the parallelization (the job-generating
program, the commutativity-aware scheduler, and its correctness theorem
`Correctness.main_theorem_sync`) and of the soundness and stability of the
commutativity specifications of the paper's examples.

Tested with Rocq 9.0 and 9.3.  The theorems depend only on the axiom
`functional_extensionality_dep`.  To build:

    rocq makefile -f _CoqProject -o Makefile.rocq
    make -f Makefile.rocq

(with Coq 8.x, use `coq_makefile` instead of `rocq makefile`).  The paper's
`[Rocq: File.name]` tags refer to the definition or lemma `name` in `File.v`.

In the repository, `rocq/Makefile` is the authors' own: it defaults to the macOS Rocq Platform
(override with `make COQC='rocq compile -R . ""'`), and `make appendix`
regenerates the paper's appendix of examples in the `global-commutativity`
repository, which must be a sibling of this one.

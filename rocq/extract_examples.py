#!/usr/bin/env python3
"""Generate popl27/rocq-examples.tex of the global-commutativity repository,
which must be a sibling of this repository, from the BEGIN/END regions of the
Rocq sources, so that the paper's appendix shows the mechanized examples
verbatim.  Run from this directory (or via `make appendix`)."""

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.join(HERE, "..", "..", "global-commutativity", "popl27")
OUT = os.path.join(PAPER, "rocq-examples.tex")
if not os.path.isdir(PAPER):
    sys.exit("extract_examples.py: %s not found; global-commutativity must be "
             "a sibling of this repository" % os.path.normpath(PAPER))

# Listings use mathescape: $...$ in the code is typeset as math.
UNICODE = {
    "σ": r"$\sigma$", "φ": r"$\varphi$", "Π": r"$\Pi$", "⊕": r"$\oplus$",
    "⟨": r"$\langle$", "⟩": r"$\rangle$", "↝": r"$\leadsto$",
    "↾": r"$\upharpoonright$", "∪": r"$\cup$", "≠": r"$\neq$",
    "…": r"$\ldots$", "—": "--", "–": "-", "§": "Sec. ",
}


def regions(path):
    src = open(os.path.join(HERE, path), encoding="utf-8").read()
    out = {}
    for m in re.finditer(r"\(\* BEGIN (\S+) \*\)\n(.*?)\n\(\* END \1 \*\)", src, re.S):
        out[m.group(1)] = m.group(2).strip("\n")
    return out


def escape(code):
    # x̄ (letter + combining macron) -> \bar{x}
    if "$" in code:
        sys.exit("'$' in Rocq source conflicts with mathescape")
    code = re.sub("(.)\u0304", lambda m: "$\\bar{%s}$" % m.group(1), code)
    code = code.replace("ȳ", "$\\bar{y}$")
    for k, v in UNICODE.items():
        code = code.replace(k, v)
    bad = sorted({c for c in code if ord(c) > 127})
    if bad:
        sys.exit("unmapped non-ASCII characters: %r" % bad)
    return code


def listing(code):
    return "\\begin{lstlisting}[style=rocq]\n" + escape(code) + "\n\\end{lstlisting}\n"


R = {}
for f in ["Commutativity.v", "Examples.v", "JobGen.v", "Stability.v"]:
    R.update(regions(f))

CORE = [
    ("core:ncb", r"An NCB declaration $\nblock{f}\langle\bar{x}\rangle:\{s_\nblock{f}\}$, with the scoping facts read off the program text: parameters, the variables $In_\nblock{f}$ (empty in the paper body), and body locals. The frame is held by the fragment-local state."),
    ("core:merge", r"$\sigma_l \oplus \sigma_{gl}$ (Sec.~\ref{sec:prelim}): the local state wins on the frame. Locations are scalar variables and array cells; an array is local or shared as a whole."),
    ("core:run", r"$\langle s, \sigma_l \oplus \sigma_{gl}\rangle \leadsto^* \langle \sskip, \sigma_l' \oplus \sigma_{gl}'\rangle$, discarding $\sigma_l'$."),
    ("core:wf", r"Well-formedness (Def.~\ref{def:well-formed})."),
    ("core:cvar", r"Variables of a condition, associated with $gl$, $\nblock{f}$, or $\nblock{g}$ (Def.~\ref{def:var-assoc}). In the examples, \texttt{Gl x}, \texttt{Fp x}, \texttt{Gp x} abbreviate \texttt{CEVar (VGl x)}, \texttt{CEVar (VF x)}, \texttt{CEVar (VG x)}."),
    ("core:valid", r"Def.~\ref{Valid NCB Commutativity Condition}."),
    ("core:entry", r"A valid specification entry: well-formed, well-associated, and sound."),
    # overtaking rule (paused): ("core:stable", r"Stable conditions (Def.~\ref{def:stable}). \texttt{x}, \texttt{a}, \texttt{b} are $\nblock{h}$, $\nblock{f}$, $\nblock{g}$, and \texttt{$\varphi$ba} is $\varphi^{\nblock{g}}_{\nblock{f}}$, evaluated with $\nblock{g}$'s state first."),
]

EXAMPLES = [
    ("example:intro", r"Introduction (Sec.~\ref{sec:intro})."),
    ("example:overview1", r"Sec.~\ref{sec:overview}, first example."),
    ("example:overview2", r"Sec.~\ref{sec:overview}, second example."),
    ("example:multiloop", r"Sec.~\ref{sec:overview}, multiple loops."),
    ("example:motivation", r"Ex.~\ref{ex:motivation}."),
    ("example:sec4", r"Sec.~\ref{sec:ncb}, NCB syntax example, and why the earlier version violated (W1)."),
    ("example:scopes", r"Fig.~\ref{fig:scopes}."),
    ("example:scopesgen", r"Fig.~\ref{fig:scopes-gen}, with $In_\nblock{f}$ and $In_\nblock{g}$."),
    ("example:k", r"Why (W2) is needed (Apx.~\ref{apx:in-vars})."),
    # overtaking rule (paused): ("example:stable", r"Ex.~\ref{ex:motivation} is valid in both orientations and stable: all eight triples of $\nblock{f}$ and $\nblock{g}$ (Def.~\ref{def:stable}). \texttt{cond\_swap} exchanges the roles of the two NCBs in a condition."),
    ("example:pq", r"Fig.~\ref{fig:psdswp} (Sec.~\ref{sec:execution_model}). The mechanization shows that the entry is \emph{not} sound as written, because \code{q} is declared outside $\nblock{f}$ and written by both instances. Declaring \code{q} inside $\nblock{f}$ makes the instances commute for all rows."),
]

JOBGEN = [
    ("jobgen:defs", r"The AST annotated with parallelization-graph vertices, and \textsc{GetDataDependences}."),
    ("jobgen:recon", r"\textproc{ReconstructAST} and \mkJobGenProg."),
    ("jobgen:inline", r"Inlining $\newJob$ statements."),
    ("jobgen:faithful", r"Faithfulness (Lemma~\ref{lem:faithful-outline}). The lemma \texttt{recon\_inlines} generalizes the statement to any vertex and any task table containing the generated tasks."),
    ("jobgen:example", r"The running example: \mkJobGenProg{} produces the tasks of Fig.~\ref{fig:jobgenprog}."),
    ("jobgen:figex", r"The AST reconstruction example of Sec.~\ref{sec:analysis}."),
]

parts = []
parts.append(r"""% Generated by rocq/extract_examples.py from the Rocq sources -- do not edit.
% claudeAdd: whole appendix
\lstdefinelanguage{Rocq}{
  morekeywords={Definition,Fixpoint,Inductive,Record,Theorem,Lemma,Example,
    Corollary,Proof,Qed,Variables,Section,End,Notation,match,with,end,fun,
    forall,exists,let,in,if,then,else,Type,Prop},
  morecomment=[s]{(*}{*)},
  morestring=[b]",
  sensitive=true}
% escapechar={} overrides the global escapechar=| (definitions.sty): Rocq uses | in match arms.
\lstdefinestyle{rocq}{language=Rocq,basicstyle=\ttfamily\scriptsize,
  keywordstyle=\bfseries,commentstyle=\itshape,breaklines=true,keepspaces=true,
  showstringspaces=false,mathescape=true,escapechar={},xleftmargin=0pt,aboveskip=2pt,belowskip=4pt}

\section{\claudeAdd{Rocq mechanization of the examples}}
\label{apx:rocq-examples}
\claudeAdd{This appendix shows the exact Rocq text, extracted from the sources, for every example of the paper. For each commutativity specification entry we prove \texttt{valid\_entry}: the pair is well-formed (W1, W2, scoping), the condition only mentions parameters and shared variables, and the condition is sound (Def.~\ref{Valid NCB Commutativity Condition}). Proofs are by the tactic \texttt{solve\_entry}, which computes the four runs of Def.~\ref{Valid NCB Commutativity Condition} symbolically and compares the final shared states location by location. The language has integer values, arrays (\texttt{a !! e} reads \code{a[e]}, \texttt{a <[ e ]> ::= e'} stores), and calls of pure functions such as \code{calc}, which are section variables, so each result holds for all such functions. The paper's \texttt{\&\&}, \texttt{||}, \texttt{\%} are written \texttt{/\textbackslash}, \texttt{\textbackslash/}, \texttt{mod}. In a condition, \texttt{Fp x} and \texttt{Gp x} are the positional aliases of the parameter \code{x} of the first and second NCB of the entry (so the paper's \code{j} or \code{i'} is \texttt{Gp "i"}), and \texttt{Gl x} is a shared variable. Apart from functional extensionality (used only for Fig.~\ref{fig:psdswp}), the results below use no axioms.}
""")

parts.append("\\subsection{\\claudeAdd{Core definitions}}\n")
for key, text in CORE:
    parts.append("\\noindent\\claudeAdd{%s}\n%s" % (text, listing(R[key])))

parts.append("\\subsection{\\claudeAdd{Examples}}\n")
for key, text in EXAMPLES:
    parts.append("\\smallskip\\noindent\\claudeAdd{%s}\n%s" % (text, listing(R[key])))

parts.append("\\subsection{\\claudeAdd{ReconstructAST and faithfulness}}\n")
parts.append("\\claudeAdd{We mechanize \\textproc{ReconstructAST} and \\mkJobGenProg{} (Sec.~\\ref{sec:analysis}) and prove Lemma~\\ref{lem:faithful-outline}: inlining the job-generating program gives back the original program. The parallelization graph is given as an annotation of the AST, assigning each statement to a vertex; task ids are vertex ids. The graph is well-formed when no vertex is carved out twice. Because NCB wrappers stay in the task bodies, inlining yields the original program exactly. In the execution model (\\texttt{Jobs.v}), {\\sc ForkTask} executes the generated $\\newJob$ statements.}\n")
for key, text in JOBGEN:
    parts.append("\\smallskip\\noindent\\claudeAdd{%s}\n%s" % (text, listing(R[key])))

missing = [k for k, _ in CORE + EXAMPLES + JOBGEN if k not in R]
unused = sorted(set(R) - {k for k, _ in CORE + EXAMPLES + JOBGEN})
if missing:
    sys.exit("missing regions: %r" % missing)
if unused:
    print("note: regions not in the appendix: %r" % unused)

open(OUT, "w", encoding="ascii").write("\n".join(parts))
print("wrote", os.path.normpath(OUT))

# Defaults are for the macOS Rocq Platform; elsewhere override, e.g.
#   make COQC='rocq compile -R . ""'
ROCQ_BIN ?= /Applications/Rocq-Platform~9.0~2025.08.app/Contents/Resources/bin
ROCQLIB  ?= /Applications/Rocq-Platform~9.0~2025.08.app/Contents/Resources/lib/coq
COQC     ?= ROCQLIB=$(ROCQLIB) $(ROCQ_BIN)/coqc
COQDEP   ?= ROCQLIB=$(ROCQLIB) $(ROCQ_BIN)/coqdep

VFILES := Language.v Commutativity.v Examples.v Jobs.v Linearization.v JobGen.v Counterexample.v Stability.v Overtake.v Counterexample2.v Canonical.v ProgramOrder.v Sequential.v Inline.v Footprint.v Spawns.v SpawnOrder.v SpawnExec.v WaitsComplete.v Spawners.v Interleave.v Correctness.v
VOFILES := $(VFILES:.v=.vo)

.PHONY: all clean appendix

all: $(VOFILES)

# Compile order derived from explicit dependencies below.
# Add new files by appending to VFILES and adding a dep line.

Language.vo: Language.v
	$(COQC) $<

Commutativity.vo: Commutativity.v Language.vo
	$(COQC) $<

Examples.vo: Examples.v Language.vo Commutativity.vo
	$(COQC) $<

Jobs.vo: Jobs.v Language.vo Commutativity.vo
	$(COQC) $<

Linearization.vo: Linearization.v Language.vo Commutativity.vo Jobs.vo
	$(COQC) $<

Sequential.vo: Sequential.v Language.vo Commutativity.vo Jobs.vo Linearization.vo Stability.vo Overtake.vo ProgramOrder.vo
	$(COQC) $<

Inline.vo: Inline.v Language.vo Commutativity.vo Jobs.vo JobGen.vo Linearization.vo Sequential.vo
	$(COQC) $<

Footprint.vo: Footprint.v Language.vo Commutativity.vo Jobs.vo Linearization.vo Overtake.vo Sequential.vo Inline.vo
	$(COQC) $<

Spawns.vo: Spawns.v Language.vo Commutativity.vo Jobs.vo Linearization.vo Stability.vo Overtake.vo ProgramOrder.vo Sequential.vo Inline.vo Footprint.vo
	$(COQC) $<

SpawnOrder.vo: SpawnOrder.v Language.vo Commutativity.vo Jobs.vo Linearization.vo Stability.vo Overtake.vo Canonical.vo ProgramOrder.vo Spawns.vo
	$(COQC) $<

SpawnExec.vo: SpawnExec.v Language.vo Commutativity.vo Jobs.vo Linearization.vo Stability.vo Overtake.vo Canonical.vo ProgramOrder.vo Sequential.vo Inline.vo Footprint.vo Spawns.vo SpawnOrder.vo
	$(COQC) $<

WaitsComplete.vo: WaitsComplete.v Language.vo Commutativity.vo Jobs.vo Linearization.vo Stability.vo Overtake.vo Canonical.vo ProgramOrder.vo Spawns.vo SpawnOrder.vo SpawnExec.vo
	$(COQC) $<

Spawners.vo: Spawners.v Language.vo Commutativity.vo Jobs.vo Linearization.vo ProgramOrder.vo Spawns.vo SpawnOrder.vo SpawnExec.vo WaitsComplete.vo
	$(COQC) $<

Interleave.vo: Interleave.v Language.vo Commutativity.vo Jobs.vo Linearization.vo Stability.vo Overtake.vo Canonical.vo ProgramOrder.vo Sequential.vo Inline.vo Footprint.vo Spawns.vo SpawnOrder.vo SpawnExec.vo WaitsComplete.vo Spawners.vo
	$(COQC) $<

Correctness.vo: Correctness.v Language.vo Commutativity.vo Examples.vo Jobs.vo Linearization.vo Stability.vo ProgramOrder.vo JobGen.vo Sequential.vo Inline.vo Footprint.vo Spawns.vo SpawnOrder.vo SpawnExec.vo WaitsComplete.vo Spawners.vo Interleave.vo
	$(COQC) $<

JobGen.vo: JobGen.v Language.vo Commutativity.vo Jobs.vo Examples.vo
	$(COQC) $<

Counterexample.vo: Counterexample.v Language.vo Commutativity.vo Jobs.vo Linearization.vo
	$(COQC) $<

Stability.vo: Stability.v Language.vo Commutativity.vo Examples.vo
	$(COQC) $<

Overtake.vo: Overtake.v Language.vo Commutativity.vo Jobs.vo Linearization.vo Examples.vo Stability.vo
	$(COQC) $<

Counterexample2.vo: Counterexample2.v Language.vo Commutativity.vo Jobs.vo Linearization.vo Stability.vo Counterexample.vo
	$(COQC) $<

Canonical.vo: Canonical.v Language.vo Commutativity.vo Jobs.vo Linearization.vo Stability.vo Overtake.vo
	$(COQC) $<

ProgramOrder.vo: ProgramOrder.v Language.vo Commutativity.vo Jobs.vo Linearization.vo Stability.vo Overtake.vo Canonical.vo
	$(COQC) $<

# The paper appendix listing the mechanized examples, written to
# popl27/rocq-examples.tex of the global-commutativity repository, which must
# be a sibling of this repository.
PAPER_DIR := ../../global-commutativity/popl27

appendix: Examples.v JobGen.v
	@test -d $(PAPER_DIR) || { echo "make appendix: $(PAPER_DIR) not found; global-commutativity must be a sibling of this repository" >&2; exit 1; }
	python3 extract_examples.py

clean:
	rm -f $(VOFILES) $(VFILES:.v=.vok) $(VFILES:.v=.vos) $(VFILES:.v=.glob)

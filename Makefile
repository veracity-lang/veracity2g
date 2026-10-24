# Defaults are for the macOS Rocq Platform; elsewhere override, e.g.
#   make COQC='rocq compile -R . ""'
ROCQ_BIN ?= /Applications/Rocq-Platform~9.0~2025.08.app/Contents/Resources/bin
ROCQLIB  ?= /Applications/Rocq-Platform~9.0~2025.08.app/Contents/Resources/lib/coq
COQC     ?= ROCQLIB=$(ROCQLIB) $(ROCQ_BIN)/coqc
COQDEP   ?= ROCQLIB=$(ROCQLIB) $(ROCQ_BIN)/coqdep

VFILES := Language.v Commutativity.v Examples.v Jobs.v Linearization.v Correctness.v JobGen.v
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

Correctness.vo: Correctness.v Language.vo Commutativity.vo Examples.vo Jobs.vo Linearization.vo
	$(COQC) $<

JobGen.vo: JobGen.v Language.vo Commutativity.vo Jobs.vo Examples.vo
	$(COQC) $<

# The paper appendix listing the mechanized examples (../popl27/rocq-examples.tex).
appendix: Examples.v JobGen.v
	python3 extract_examples.py

clean:
	rm -f $(VOFILES) $(VFILES:.v=.vok) $(VFILES:.v=.vos) $(VFILES:.v=.glob)

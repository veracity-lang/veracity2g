ROCQ_BIN := /Applications/Rocq-Platform~9.0~2025.08.app/Contents/Resources/bin
ROCQLIB   := /Applications/Rocq-Platform~9.0~2025.08.app/Contents/Resources/lib/coq
COQC      := ROCQLIB=$(ROCQLIB) $(ROCQ_BIN)/coqc
COQDEP    := ROCQLIB=$(ROCQLIB) $(ROCQ_BIN)/coqdep

VFILES := Language.v Commutativity.v Jobs.v Linearization.v Correctness.v
VOFILES := $(VFILES:.v=.vo)

.PHONY: all clean

all: $(VOFILES)

# Compile order derived from explicit dependencies below.
# Add new files by appending to VFILES and adding a dep line.

Language.vo: Language.v
	$(COQC) $<

Commutativity.vo: Commutativity.v Language.vo
	$(COQC) $<

Jobs.vo: Jobs.v Language.vo Commutativity.vo
	$(COQC) $<

Linearization.vo: Linearization.v Language.vo Commutativity.vo Jobs.vo
	$(COQC) $<

Correctness.vo: Correctness.v Language.vo Commutativity.vo Jobs.vo Linearization.vo
	$(COQC) $<

clean:
	rm -f $(VOFILES) $(VFILES:.v=.vok) $(VFILES:.v=.vos) $(VFILES:.v=.glob)

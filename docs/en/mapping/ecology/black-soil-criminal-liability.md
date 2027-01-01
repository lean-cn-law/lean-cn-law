## Black Soil Protection Law Art. 36: Criminal Liability Where a Crime Is Constituted

Article 36 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) provides that where this Law is violated and a crime is constituted, criminal liability is pursued according to law.

Module `CnLaw.Semantics.Ecology.BlackSoil.CriminalLiability`, namespace `CnLaw.Semantics.BlackSoil.CriminalLiability`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 36 | Where this Law is violated ∧ a crime is constituted, criminal liability is pursued according to law; if either precondition is not established, not triggered. | `art36_iff`, `art36_negated_iff`, `art36_edges` |

**Not included.** Specific findings on violation of this Law, crime constitution and criminal liability are left to external facts or authoritative interpretation.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.CriminalLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/CriminalLiability.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第036条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-criminal-liability.json`](../../../../data/semantic_coverage/black-soil-criminal-liability.json).

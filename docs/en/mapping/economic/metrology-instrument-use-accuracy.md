## Metrology Law Art. 16: use of measuring instruments must not destroy accuracy or harm interests

The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26), Article 16: using measuring instruments must not destroy their accuracy or harm the interests of the State and consumers.

Module `CnLaw.Semantics.Economic.Metrology.InstrumentUseAccuracy`, namespace `CnLaw.Semantics.Economic.Metrology.InstrumentUseAccuracy`. Distinct from the existing `Metrology` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 16 (prohibition on use) | Uses measuring instruments ∧ does not destroy accuracy ∧ does not harm State/consumer interests → Article 16 satisfied. | `art16_instrument_use_accuracy_iff`, `art16_instrument_use_accuracy_negated_iff`, `art16_instrument_use_accuracy_edges` |

**Outside this module.** The assessment of use, accuracy and harm to interests — all determined by external norms or facts.

**Scope note.** Article 16 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.Metrology.InstrumentUseAccuracy`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.InstrumentUseAccuracy.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_005/articles/第016条.md`; national coverage entries are in [`data/semantic_coverage/metrology-instrument-use-accuracy.json`](../../../../data/semantic_coverage/metrology-instrument-use-accuracy.json).

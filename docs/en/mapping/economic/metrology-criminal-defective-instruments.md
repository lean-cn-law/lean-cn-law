## Metrology Law Art. 28: criminal liability for defective measuring instruments causing casualties or major property loss

The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26), Article 28: whoever violates this Law by manufacturing, repairing or selling nonconforming measuring instruments and causes personal injury or death or major property loss is subject to criminal liability of the directly responsible personnel of the individual or unit in accordance with the provisions of the Criminal Law.

Module `CnLaw.Semantics.Economic.Metrology.CriminalLiabilityForDefectiveInstruments`, namespace `CnLaw.Semantics.Economic.Metrology.CriminalLiabilityForDefectiveInstruments`. Distinct from the existing `Metrology` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 28 (criminal liability) | Violates Law ∧ manufactures/repairs/sells nonconforming instruments ∧ causes personal injury/death or major property loss ∧ criminal liability per Criminal Law → Article 28 satisfied. | `art28_criminal_liability_iff`, `art28_criminal_liability_negated_iff`, `art28_criminal_liability_edges` |

**Outside this module.** The assessment of violations, nonconformity, casualties/major loss and criminal liability — all determined by external norms or facts.

**Scope note.** Article 28 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.Metrology.CriminalLiabilityForDefectiveInstruments`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.CriminalLiabilityForDefectiveInstruments.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_005/articles/第028条.md`; national coverage entries are in [`data/semantic_coverage/metrology-criminal-defective-instruments.json`](../../../../data/semantic_coverage/metrology-criminal-defective-instruments.json).

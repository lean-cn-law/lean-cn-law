## Red Cross Law Art. 28: Liability of Government Department Staff for Abuse of Power etc.

Article 28 of the PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08) provides for disciplinary sanctions and criminal liability where relevant government departments or their staff abuse power, derelict duties or engage in favouritism in supervision.

Module `CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability`, namespace `CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability`. It does not duplicate existing `RedCrossSociety` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 28 disciplinary sanction | Government department or staff ∧ (abuse of power ∨ dereliction of duty ∨ favouritism) ∧ lawful disciplinary sanction on directly responsible persons → disciplinary sanction holds. | `art28_disciplinary_sanction_iff`, `art28_disciplinary_sanction_negated_iff`, `art28_disciplinary_sanction_edges` |
| Art. 28 criminal liability | Government department or staff ∧ (abuse of power ∨ dereliction of duty ∨ favouritism) ∧ constitutes crime ∧ criminal liability pursued → criminal liability holds. | `art28_criminal_liability_iff`, `art28_criminal_liability_negated_iff`, `art28_criminal_liability_edges` |

**Not included.** Specific findings on subject, abuse of power, dereliction, favouritism, sanctions, crime and criminal liability are left to external facts or authoritative interpretation.

**Usage note.** The clauses are modeled separately and share the complete quotation of Art. 28; the three conducts are a disjunction. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/SupervisionAbuseLiability.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第028条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-supervision-abuse-liability.json`](../../../../data/semantic_coverage/red-cross-supervision-abuse-liability.json).

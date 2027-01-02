## Electronic Signature Law Art. 7: Data Messages Not Rejected as Evidence Solely for Electronic Form

Article 7 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) provides that data messages may not be rejected as evidence solely because they were generated, sent, received or stored by electronic, optical, magnetic or similar means.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.EvidenceAdmissibility`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.EvidenceAdmissibility`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 7 (evidence admissibility) | Not produced by electronic means ∨ not rejected as evidence solely for electronic means → Art. 7 holds. | `art7_evidence_admissibility_iff`, `art7_evidence_admissibility_negated_iff`, `art7_evidence_admissibility_edges` |

**Not included.** Specific findings on producing means and rejection as evidence are left to external facts or authoritative interpretation.

**Usage note.** Art. 7 is conditional. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.EvidenceAdmissibility`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/EvidenceAdmissibility.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第007条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-evidence-admissibility.json`](../../../../data/semantic_coverage/electronic-signature-evidence-admissibility.json).

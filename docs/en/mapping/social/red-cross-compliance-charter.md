## Red Cross Law Art. 4: Compliance, International Principles and Charter Legality

Article 4 of the PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08) provides in two paragraphs that the Red Cross Society of China observes the Constitution and laws, follows the fundamental principles of the International Red Cross and Red Crescent Movement, works in accordance with the Geneva Conventions and the Charter independently, and that the National Congress formulates or amends the Charter according to law without conflicting with the Constitution and laws.

Module `CnLaw.Semantics.Social.RedCrossSociety.ComplianceAndCharter`, namespace `CnLaw.Semantics.Social.RedCrossSociety.ComplianceAndCharter`. It does not duplicate existing `RedCrossSociety` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 4(1) (compliance and principles) | Observes Constitution and laws ∧ follows fundamental principles ∧ acts per Geneva Conventions and Charter ∧ works independently → paragraph 1 holds. | `art4_compliance_and_principles_iff`, `art4_compliance_and_principles_negated_iff`, `art4_compliance_and_principles_edges` |
| Art. 4(2) (charter formulation) | National Congress formulates or amends the Charter according to law ∧ Charter does not conflict with Constitution and laws → paragraph 2 holds. | `art4_charter_formulation_iff`, `art4_charter_formulation_negated_iff`, `art4_charter_formulation_edges` |

**Not included.** Specific findings on compliance, principles, conventions and Charter, independence, charter amendment and conflict are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Social.RedCrossSociety.ComplianceAndCharter`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/ComplianceAndCharter.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; 20/20 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第004条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-compliance-charter.json`](../../../../data/semantic_coverage/red-cross-compliance-charter.json).

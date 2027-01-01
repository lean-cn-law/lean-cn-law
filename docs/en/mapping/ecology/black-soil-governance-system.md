## Black Soil Protection Law Art. 6: Leadership and Coordination Mechanism for Black Soil Protection

Article 6 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) has three paragraphs covering State Council and four provincial governments' leadership and responsibility, coordination mechanisms by county-level and above local governments, and township governments' assistance, promotion and supervision duties.

Module `CnLaw.Semantics.Ecology.BlackSoil.GovernanceSystem`, namespace `CnLaw.Semantics.BlackSoil.GovernanceSystem`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 6 para. 1 | Strengthen leadership/coordination/supervision and overall policy ∧ four provincial governments responsible for quantity, quality and ecological environment → para. 1 holds. | `art6_paragraph1_iff`, `art6_paragraph1_negated_iff`, `art6_paragraph1_edges` |
| Art. 6 para. 2 | Establish coordination mechanism ∧ strengthen guidance ∧ clarify responsibilities ∧ promote implementation → para. 2 holds. | `art6_paragraph2_iff`, `art6_paragraph2_negated_iff`, `art6_paragraph2_edges` |
| Art. 6 para. 3 | Assist organization/implementation ∧ promote suitable measures ∧ urge fulfilment of obligations → para. 3 holds. | `art6_paragraph3_iff`, `art6_paragraph3_negated_iff`, `art6_paragraph3_edges` |

**Not included.** Specific findings on leadership/coordination, implementation of responsibilities, promotion and supervision are left to external facts or authoritative interpretation; "other relevant departments" is non-exhaustive.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.GovernanceSystem`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/GovernanceSystem.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第006条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-governance-system.json`](../../../../data/semantic_coverage/black-soil-governance-system.json).

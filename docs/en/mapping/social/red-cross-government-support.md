## Red Cross Law Art. 5: Support, Safeguard and Supervision by Governments

Article 5 of the PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08) provides that people's governments at all levels support and fund the Red Cross, safeguard its lawful performance of duties, and supervise its activities.

Module `CnLaw.Semantics.Social.RedCrossSociety.GovernmentSupportAndSupervision`, namespace `CnLaw.Semantics.Social.RedCrossSociety.GovernmentSupportAndSupervision`. It does not duplicate existing `RedCrossSociety` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 5 (support, safeguard and supervision) | Governments at all levels support and fund ∧ safeguard lawful performance of duties ∧ supervise activities → Art. 5 holds. | `art5_government_support_and_supervision_iff`, `art5_government_support_and_supervision_negated_iff`, `art5_government_support_and_supervision_edges` |

**Not included.** Specific performance and findings on support/funding, safeguarding duties and supervision are left to external facts or authoritative interpretation.

**Usage note.** Art. 5 is a conjunction of three requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Social.RedCrossSociety.GovernmentSupportAndSupervision`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/GovernmentSupportAndSupervision.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第005条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-government-support.json`](../../../../data/semantic_coverage/red-cross-government-support.json).

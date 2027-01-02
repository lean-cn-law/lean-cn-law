## Rural Revitalization Promotion Law Art. 73: Liability for Failure to Perform Duties and for Violations

Article 73 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) has two paragraphs: paragraph 1 provides that where people's governments at all levels and their relevant departments fail to perform or improperly perform their duties in rural revitalization promotion, accountability is pursued and sanctions are imposed on directly responsible persons; paragraph 2 provides that violations of laws and regulations on agricultural product quality safety, ecological environmental protection, land management and other matters are punished by competent departments according to law, and criminal liability is pursued where a crime is constituted.

Module `CnLaw.Semantics.Economic.RuralRevitalization.Liability`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.Liability`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 73 para. 1 | Where failure or improper performance holds, accountability ∧ sanctions must both hold; any failed consequence yields negation; an unestablished condition is treated as not triggered. | `art73_paragraph1_iff`, `art73_paragraph1_negated_iff`, `art73_paragraph1_edges` |
| Art. 73 para. 2 | Where a violation holds, punishment by competent departments according to law is required; where violation and crime both hold, criminal liability is required. | `art73_paragraph2_iff`, `art73_paragraph2_negated_iff`, `art73_paragraph2_edges` |

**Not included.** Determination of failure or improper performance, violations, crime constitution, accountability, sanctions, punishment and criminal liability is left to external facts or authoritative interpretation; "other laws and regulations" is non-exhaustive.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`: an unestablished condition is treated as not triggered; an established condition with a failed consequence yields negation; undetermined values propagate only where they can affect the result and never collapse into negation. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.Liability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/Liability.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第073条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-liability.json`](../../../../data/semantic_coverage/rural-revitalization-liability.json).

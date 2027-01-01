## Rural Revitalization Promotion Law Art. 56: Coordinated Urban-Rural Industry and Farmer-Linking Incentives

Article 56 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) requires people's governments at or above the county level to take measures to promote coordinated urban-rural industrial development, establish farmer-linking incentive mechanisms on the basis of safeguarding farmers' principal status, and achieve a diversified rural economy and whole-chain agricultural industry development.

Module `CnLaw.Semantics.Economic.RuralRevitalization.IndustryCoordination`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.IndustryCoordination`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 56 | Coordinated urban-rural industrial development ∧ farmer-linking incentive mechanism on the basis of safeguarding farmers' principal status ∧ diversified rural economy and whole agricultural industry chain development → Art. 56 holds. | `art56_iff`, `art56_negated_iff`, `art56_edges` |

**Not included.** Whether the three requirements are met, and the meaning of "farmer-linking incentive mechanism", "diversified rural economy" and "whole agricultural industry chain", are left to external facts or authoritative interpretation; "people's governments at or above the county level" is treated as the responsible subject without separate subject-type gating.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.IndustryCoordination`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/IndustryCoordination.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第056条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-industry-coordination.json`](../../../../data/semantic_coverage/rural-revitalization-industry-coordination.json).

## Rural Revitalization Promotion Law Art. 57: Encouraging Urban Employment and Equal Employment Protection

Article 57 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) requires people's governments at all levels and their relevant departments to take measures to encourage farmers to work in cities, fully implement equal employment and equal pay for equal work between urban and rural workers, and safeguard migrant workers' wage payment and social security rights according to law.

Module `CnLaw.Semantics.Economic.RuralRevitalization.EmploymentRights`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.EmploymentRights`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 57 | Encouraging farmers' urban employment ∧ full implementation of equal employment and equal pay ∧ lawful safeguard of wage payment ∧ lawful safeguard of social security rights → Art. 57 holds. | `art57_iff`, `art57_negated_iff`, `art57_edges` |

**Not included.** Whether the four requirements are met, and the meaning of "equal employment, equal pay for equal work" and "safeguard according to law", are left to external facts or authoritative interpretation; "people's governments at all levels and their relevant departments" are treated as the responsible subjects without separate subject-type gating.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.EmploymentRights`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/EmploymentRights.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第057条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-employment-rights.json`](../../../../data/semantic_coverage/rural-revitalization-employment-rights.json).

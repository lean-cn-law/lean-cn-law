## Rural Revitalization Promotion Law Art. 60: New Agricultural Subsidy Policy System

Article 60 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) requires the State, in accordance with the principles of increasing the total amount, optimizing the existing stock and improving efficiency, to build a new agricultural subsidy policy system oriented towards high-quality green development.

Module `CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalSubsidies`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalSubsidies`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 60 | Increasing total amount ∧ optimizing existing stock ∧ improving efficiency ∧ building a new agricultural subsidy policy system oriented towards high-quality green development → Art. 60 holds. | `art60_iff`, `art60_negated_iff`, `art60_edges` |

**Not included.** Specific findings on the three principles and the meaning of "high-quality green development" and "new agricultural subsidy policy system" are left to external facts or authoritative interpretation.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalSubsidies`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/AgriculturalSubsidies.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第060条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-agricultural-subsidies.json`](../../../../data/semantic_coverage/rural-revitalization-agricultural-subsidies.json).

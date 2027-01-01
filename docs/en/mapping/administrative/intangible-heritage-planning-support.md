## Intangible Cultural Heritage Law Art. 6: Planning, Budget and Regional Support

Article 6 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides in two paragraphs that county-level and above governments include intangible heritage protection and preservation in their socio-economic plans and budgets, and that the State supports protection and preservation work in ethnic, border and poverty regions.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.PlanningAndFiscalSupport`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.PlanningAndFiscalSupport`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 6(1) (planning and budget) | County-level or above government ∧ includes in socio-economic plan ∧ includes protection funds in fiscal budget → paragraph 1 holds. | `art6_planning_and_budget_iff`, `art6_planning_and_budget_negated_iff`, `art6_planning_and_budget_edges` |
| Art. 6(2) (regional support) | Ethnic, border or poverty region ∧ State supports protection and preservation → paragraph 2 holds. | `art6_regional_support_iff`, `art6_regional_support_negated_iff`, `art6_regional_support_edges` |

**Not included.** Specific findings on government level, planning inclusion, budget inclusion, regional category and State support are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.PlanningAndFiscalSupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/PlanningAndFiscalSupport.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; 16/16 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第006条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-planning-support.json`](../../../../data/semantic_coverage/intangible-heritage-planning-support.json).

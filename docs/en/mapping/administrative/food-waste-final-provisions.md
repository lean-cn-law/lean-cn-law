## Anti-Food Waste Law Arts. 24–27, 31–32: Kitchen Waste Reduction, Nutrition/Support, Reporting, Local Measures and Commencement (Thematic Batch)

This thematic batch covers Art. 24 kitchen waste source reduction, Art. 25 nutrition monitoring/popularisation, Art. 26 government support/government procurement/tax policy (three paragraphs), Art. 27 reporting and handling, Art. 31 local specific measures and Art. 32 commencement (promulgation date 2021-04-29).

Module `CnLaw.Semantics.Administrative.FoodWaste.FinalProvisions`, namespace `CnLaw.Semantics.FoodWaste.FinalProvisions`. It does not duplicate existing modules or the previous three batches; after this batch all 32 articles of the Anti-Food Waste Law have open PR coverage.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 24 | Where kitchen waste is generated, source reduction obligation must be fulfilled according to law; no generation not triggered. | `art24_iff`, `art24_negated_iff`, `art24_edges` |
| Art. 25 | Nutrition monitoring ∧ knowledge popularisation ∧ scientific dietary habits ∧ reduced disease risk → Art. 25 holds. | `art25_iff`, `art25_negated_iff`, `art25_edges` |
| Art. 26 para. 1 | County-level and above governments take measures ∧ support S&T development for preventing waste → para. 1 holds. | `art26_support_iff`, `art26_support_negated_iff`, `art26_support_edges` |
| Art. 26 para. 2 | Government procurement of goods/services ∧ conducive to preventing waste → para. 2 holds. | `art26_procurement_iff`, `art26_procurement_negated_iff`, `art26_procurement_edges` |
| Art. 26 para. 3 | State implements tax policies ∧ conducive to preventing waste → para. 3 holds. | `art26_tax_iff`, `art26_tax_negated_iff`, `art26_tax_edges` |
| Art. 27 | Discovering food waste gives right to report ∧ receiving departments handle timely according to law → Art. 27 holds. | `art27_iff`, `art27_negated_iff`, `art27_edges` |
| Art. 31 | Based on concrete circumstances and actual needs ∧ formulate local specific anti-food-waste measures → Art. 31 holds. | `art31_iff`, `art31_negated_iff`, `art31_edges` |
| Art. 32 | A valid Gregorian date ≥ 2021-04-29 (promulgation date) → in force; earlier not in force; invalid undetermined. | `art32_iff`, `art32_negated_iff`, `art32_edges` |

**Not included in this batch.** Specific findings on kitchen waste reduction, nutrition monitoring, procurement/tax policy, report handling and local measures are left to external facts or authoritative interpretation; Art. 32 uses exact `Ymd` dates (promulgation date 2021-04-29; source metadata/publication information).

**Usage note.** All eight models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; Art. 24 uses `condition.not.or consequence`. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.FoodWaste.FinalProvisions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/FinalProvisions.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_04_074/articles/第024、025、026、027、031、032条.md`; national coverage registration is in [`data/semantic_coverage/food-waste-final-provisions.json`](../../../../data/semantic_coverage/food-waste-final-provisions.json).

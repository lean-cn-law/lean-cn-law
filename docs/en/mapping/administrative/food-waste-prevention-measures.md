## Anti-Food Waste Law Arts. 7, 9, 11–16: Prevention Measures and Standards by Food Sector (Thematic Batch)

This thematic batch covers anti-food waste measures for catering operators, schools, tourism operators, retail food operators, event organisers, individuals and families, grain processing standards and shelf-life marking (Arts. 7, 9, 11–16 of the PRC Anti-Food Waste Law, `cn_04_074`, adopted and effective 2021-04-29).

Module `CnLaw.Semantics.Administrative.FoodWaste.PreventionMeasures`, namespace `CnLaw.Semantics.FoodWaste.PreventionMeasures`. It does not duplicate existing `Enforcement`/`MediaDuties` modules or the Arts. 1–6 batch.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 7 (5 paras.) | Five operator measures ∧ no inducement/misleading to over-order ∧ menu information/utensils/packaging ∧ reward/fee disclosure ∧ digital scientific management → each paragraph holds. | `art7_measures_iff`, `art7_no_inducement_iff`, `art7_menu_info_iff`, `art7_reward_charge_iff`, `art7_digital_iff` |
| Art. 9 (2 paras.) | School monitoring/evaluation, canteen management, off-campus provider entry/exit and best selection ∧ canteen refined management, meal supply/matching, specifications/opinions, quality → each paragraph holds. | `art9_school_iff`, `art9_canteen_iff` |
| Art. 11 | Guide civilized/healthy dining ∧ reasonable group meals and reminders ∧ inclusion in quality standard grading → Art. 11 holds. | `art11_tourism_iff` |
| Art. 12 | Strengthen daily inspection ∧ classified management of near-expiry food with special marking or central display → Art. 12 holds. | `art12_retail_iff` |
| Art. 13 (2 paras.) | Oppose extravagance and encourage frugal events/atmosphere ∧ moderate preparation/ordering and civilized healthy dining for weddings/funerals etc. (conditional norm) → each paragraph holds. | `art13_governments_iff`, `art13_dining_iff` |
| Art. 14 (2 paras.) | Individual consumption concept and rational ordering/taking ∧ family habits and need-based purchase/storage/preparation → each paragraph holds. | `art14_individual_iff`, `art14_family_iff` |
| Art. 15 (2 paras.) | National standards, technology promotion, moderate processing and loss reduction ∧ operator improved storage/transport/processing, utilization and avoiding over-processing → each paragraph holds. | `art15_state_iff`, `art15_operator_iff` |
| Art. 16 (2 paras.) | Standards treat anti-food waste as important factor and maximize prevention while ensuring safety ∧ shelf-life scientific, prominent and identifiable → each paragraph holds. | `art16_standards_iff`, `art16_shelf_life_iff` |

**Exclusions.** Art. 8 unit canteens, Art. 10 delivery platforms and Art. 22 media duties already have models on main and are not duplicated; Art. 17 onward are left for subsequent thematic batches. Specific findings on measures, duties and standards are left to external facts or authoritative interpretation; Arts. 7 paras. 3–5 and 13 para. 2 include permissive/conditional norms as noted in `scopeNote`.

**Usage note.** All 17 models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; Art. 13 para. 2 uses `condition.not.or consequence`. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.FoodWaste.PreventionMeasures`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/PreventionMeasures.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_04_074/articles/第007、009、011、012、013、014、015、016条.md`; national coverage registration is in [`data/semantic_coverage/food-waste-prevention-measures.json`](../../../../data/semantic_coverage/food-waste-prevention-measures.json).

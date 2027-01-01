## Anti-Food Waste Law Arts. 1–6: General Provisions and Responsibilities (Chapter Batch)

The PRC Anti-Food Waste Law (`cn_04_074`, adopted and effective 2021-04-29) Articles 1–6 cover legislative purposes and constitutional basis, definitions of food and food waste, strict economy and principles/advocacy, government responsibilities and annual disclosure, State Council department duties, and official dining norms and frugality obligations.

Module `CnLaw.Semantics.Administrative.FoodWaste.GeneralProvisions`, namespace `CnLaw.Semantics.FoodWaste.GeneralProvisions`. It does not duplicate existing `Enforcement`/`MediaDuties` modules; this chapter-batch PR covers Arts. 1–6 together.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 | All eight legislative purposes and constitutional basis → Art. 1 holds. | `art1_iff`, `art1_negated_iff`, `art1_edges` |
| Art. 2 para. 1 | Food means food under the Food Safety Law ∧ includes foods for human consumption or drinking → definition holds. | `art2_food_iff`, `art2_food_negated_iff`, `art2_food_edges` |
| Art. 2 para. 2 | Failure to rationally use safely edible/drinkable food per functional purpose ∧ discarding/quantity reduction/quality decline → food waste definition holds. | `art2_waste_iff`, `art2_waste_negated_iff`, `art2_waste_edges` |
| Art. 3 para. 1 | Practice strict economy ∧ oppose waste → para. 1 holds. | `art3_saving_iff`, `art3_saving_negated_iff`, `art3_saving_edges` |
| Art. 3 para. 2 | Four principles ∧ technically/economic feasible measures ∧ prevent and reduce food waste → para. 2 holds. | `art3_principles_iff`, `art3_principles_negated_iff`, `art3_principles_edges` |
| Art. 3 para. 3 | Advocate civilized/healthy/resource-saving/environment-protecting consumption ∧ simple/moderate/green/low-carbon lifestyle → para. 3 holds. | `art3_consumption_iff`, `art3_consumption_negated_iff`, `art3_consumption_edges` |
| Art. 4 para. 1 | All six government tasks → para. 1 holds. | `art4_leadership_iff`, `art4_leadership_negated_iff`, `art4_leadership_edges` |
| Art. 4 para. 2 | Annual disclosure ∧ proposed strengthening measures ∧ continuous society-wide promotion → para. 2 holds. | `art4_disclosure_iff`, `art4_disclosure_negated_iff`, `art4_disclosure_edges` |
| Art. 5 paras. 1–5 | Five State Council department duties respectively → Art. 5 paragraphs hold. | `art5_development_iff` and four companion groups |
| Art. 6 para. 1 | Refine official dining norms ∧ strengthen management ∧ lead economy ∧ oppose waste → para. 1 holds. | `art6_official_iff`, `art6_official_negated_iff`, `art6_official_edges` |
| Art. 6 para. 2 | Where official activities require dining, arrange quantity/form frugally ∧ not exceed standards; no dining requirement not triggered. | `art6_dining_iff`, `art6_dining_negated_iff`, `art6_dining_edges` |

**Not included in this batch.** Art. 7 onward will be handled in subsequent thematic batches; specific findings on duties and definitions are left to external facts or authoritative interpretation; Art. 1 is a purpose clause and Art. 3 principles/advocacy and Art. 5 departmental duties are subject to external determination.

**Usage note.** All 15 models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; Art. 6 para. 2 uses the conditional norm `condition.not.or consequence`. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.FoodWaste.GeneralProvisions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/GeneralProvisions.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every paragraph quotation was checked verbatim against `corpus/national/cn_04_074/articles/第001条.md` through `第006条.md`; national coverage registration is in [`data/semantic_coverage/food-waste-general-provisions.json`](../../../../data/semantic_coverage/food-waste-general-provisions.json).

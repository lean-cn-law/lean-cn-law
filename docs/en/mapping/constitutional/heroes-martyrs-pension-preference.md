## Heroes and Martyrs Protection Law Art. 21: Pension and Preferential Treatment System and Regular Visits

Article 21 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) provides for the pension/preferential treatment system, survivors' preferential treatment in education, employment, elderly care, housing and medical care, gradual improvement in line with socioeconomic development, and regular annual visits by relevant departments and local governments.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.PensionAndPreferentialTreatment`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.PensionAndPreferentialTreatment`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 21(1) (pension/preference) | Implement system ∧ survivors enjoy listed treatments ∧ level adapts/improves → paragraph 1 holds. | `art21_pension_and_preference_iff`, `art21_pension_and_preference_negated_iff`, `art21_pension_and_preference_edges` |
| Art. 21(2) (visits) | Care about living conditions ∧ regular annual visits → paragraph 2 holds. | `art21_care_and_visits_iff`, `art21_care_and_visits_negated_iff`, `art21_care_and_visits_edges` |

**Not included.** Specific findings on the system, survivors' treatments, gradual improvement and visits are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.PensionAndPreferentialTreatment`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/PensionAndPreferentialTreatment.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; 16/16 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第021条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-pension-preference.json`](../../../../data/semantic_coverage/heroes-martyrs-pension-preference.json).

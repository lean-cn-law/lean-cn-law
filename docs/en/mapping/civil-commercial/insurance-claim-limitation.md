## Insurance Law Art. 26: Limitation Periods for Insurance Benefit Claims

Article 26 of the PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24) prescribes two-year and five-year limitation periods and their starting rule for claims under non-life and life insurance respectively.

Module `CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods`, namespace `CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods`. It does not duplicate existing `Insurance` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 26(1) (two-year limitation) | Insurance other than life insurance ∧ claim by insured or beneficiary ∧ not more than two years since knowing or should have known of the accident (`yearsSinceKnowingAccident ≤ 2`) → paragraph 1 holds. | `art26_non_life_limitation_iff`, `art26_non_life_limitation_negated_iff`, `art26_non_life_limitation_edges` |
| Art. 26(2) (five-year limitation) | Life insurance ∧ claim for benefit by insured or beneficiary ∧ not more than five years since knowing or should have known of the accident (`yearsSinceKnowingAccident ≤ 5`) → paragraph 2 holds. | `art26_life_limitation_iff`, `art26_life_limitation_negated_iff`, `art26_life_limitation_edges` |

**Not included.** Determining the type of insurance, claimant and the date of knowing or should having known of the accident is left to external facts or authoritative interpretation; the period uses exact integer years (`Nat`) with 2/3-year and 5/6-year boundary checks.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ClaimLimitationPeriods.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_010/articles/第026条.md`; national coverage registration is in [`data/semantic_coverage/insurance-claim-limitation.json`](../../../../data/semantic_coverage/insurance-claim-limitation.json).

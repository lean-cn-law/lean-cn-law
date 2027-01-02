## Insurance Law Art. 29: Prohibitions in Reinsurance

Article 29 of the PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24) prohibits the reinsurer from demanding premium from the original policyholder, prohibits the original insured from claiming directly against the reinsurer, and prohibits the ceding insurer from refusing or delaying performance of its original insurance liability on the ground that the reinsurer failed to perform.

Module `CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceProhibitions`, namespace `CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceProhibitions`. It does not duplicate existing `Insurance` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 29(1) (no premium demand from original policyholder) | No demand by the reinsurer for premium from the original policyholder → paragraph 1 holds. | `art29_reinsurer_premium_demand_iff`, `art29_reinsurer_premium_demand_negated_iff`, `art29_reinsurer_premium_demand_edges` |
| Art. 29(2) (no direct claim against reinsurer) | No claim by the original insured or beneficiary against the reinsurer → paragraph 2 holds. | `art29_claim_against_reinsurer_iff`, `art29_claim_against_reinsurer_negated_iff`, `art29_claim_against_reinsurer_edges` |
| Art. 29(3) (no refusal or delay based on non-performance) | No combination of (reinsurer fails reinsurance obligations ∧ ceding insurer refuses or delays performance of original liability) → paragraph 3 holds. | `art29_ceding_insurer_refusal_iff`, `art29_ceding_insurer_refusal_negated_iff`, `art29_ceding_insurer_refusal_edges` |

**Not included.** Specific findings on premium demand, claims, non-performance of reinsurance obligations and refusal or delay are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately; each is a prohibitory rule. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceProhibitions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ReinsuranceProhibitions.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_010/articles/第029条.md`; national coverage registration is in [`data/semantic_coverage/insurance-reinsurance-prohibitions.json`](../../../../data/semantic_coverage/insurance-reinsurance-prohibitions.json).

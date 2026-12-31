## Insurance Law Art. 25: Advance Payment and Payment of the Difference

Article 25 of the PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24) provides for advance payment where the amount cannot be determined within sixty days, and for payment of the difference after the amount is finally determined.

Module `CnLaw.Semantics.CivilCommercial.Insurance.AdvancePaymentAndDifference`, namespace `CnLaw.Semantics.CivilCommercial.Insurance.AdvancePaymentAndDifference`. It does not duplicate existing `Insurance` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 25 first clause (advance payment) | Within sixty days of receiving the claim and relevant materials (`daysSinceRequestAndMaterials ≤ 60`) ∧ amount cannot be determined ∧ pays in advance the amount determinable from available materials → first clause holds. | `art25_advance_payment_iff`, `art25_advance_payment_negated_iff`, `art25_advance_payment_edges` |
| Art. 25 second clause (payment of difference) | Final amount determined ∧ pays the corresponding difference → second clause holds. | `art25_final_difference_iff`, `art25_final_difference_negated_iff`, `art25_final_difference_edges` |

**Not included.** Determining the date of receiving the claim and materials, the amount, advance payment, final determination and payment of the difference is left to external facts or authoritative interpretation; the sixty-day period uses exact integer days with 60/61-day boundary checks.

**Usage note.** The clauses are modeled separately and share the complete quotation of Art. 25. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.Insurance.AdvancePaymentAndDifference`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/AdvancePaymentAndDifference.lean --check-downstream` (17 candidates: 17 valid, 0 invalid; 17/17 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_010/articles/第025条.md`; national coverage registration is in [`data/semantic_coverage/insurance-advance-payment-difference.json`](../../../../data/semantic_coverage/insurance-advance-payment-difference.json).

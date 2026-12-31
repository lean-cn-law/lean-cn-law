## Insurance Law Art. 23: Assessment, Notice, Payment Periods and Prohibition of Illegal Interference

Article 23 of the PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24) sets out in three paragraphs the insurer's assessment, notice and payment duties, liability for failure to perform in time, and the prohibition of illegal interference and restriction of the right to obtain benefits.

Module `CnLaw.Semantics.CivilCommercial.Insurance.ClaimAssessmentAndPayment`, namespace `CnLaw.Semantics.CivilCommercial.Insurance.ClaimAssessmentAndPayment`. It does not duplicate existing `Insurance` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 23(1) (prompt assessment) | Request received ∧ prompt assessment → first part of paragraph 1 holds. | `art23_prompt_assessment_iff`, `art23_prompt_assessment_negated_iff`, `art23_prompt_assessment_edges` |
| Art. 23(1) (30 days where complex) | Case complex ∧ no other contractual agreement ∧ `assessmentDays ≤ 30` → the 30-day deadline requirement holds. | `art23_complex_case_deadline_iff`, `art23_complex_case_deadline_negated_iff`, `art23_complex_case_deadline_edges` |
| Art. 23(1) (notice of result) | Notifies the assessment result to the insured or beneficiary → notice requirement holds. | `art23_assessment_notice_iff`, `art23_assessment_notice_negated_iff`, `art23_assessment_notice_edges` |
| Art. 23(1) (payment within 10 days after agreement) | Belongs to insurance liability ∧ agreement reached ∧ `paymentDays ≤ 10` → 10-day deadline requirement holds. | `art23_payment_within_ten_days_iff`, `art23_payment_within_ten_days_negated_iff`, `art23_payment_within_ten_days_edges` |
| Art. 23(1) (payment per agreed period) | Contract provides a payment period ∧ performs per agreement → agreed-period requirement holds. | `art23_contract_period_payment_iff`, `art23_contract_period_payment_negated_iff`, `art23_contract_period_payment_edges` |
| Art. 23(2) (liability for untimely performance) | Fails to perform paragraph 1 in time ∧ loss results → compensates loss in addition to paying the benefit. | `art23_failure_to_perform_liability_iff`, `art23_failure_to_perform_liability_negated_iff`, `art23_failure_to_perform_liability_edges` |
| Art. 23(3) (prohibition of illegal interference) | No illegal interference ∧ no restriction of the right to obtain benefits → paragraph 3 holds. | `art23_no_illegal_interference_iff`, `art23_no_illegal_interference_negated_iff`, `art23_no_illegal_interference_edges` |

**Not included.** Specific findings on receipt of request, assessment, notice, insurance liability, agreement, contractual terms, loss and illegal interference are left to external facts or authoritative interpretation; "within 30 days" and "within 10 days" use exact integer `Nat` days with 30/31 and 10/11 boundary checks.

**Usage note.** The paragraphs and clauses are modeled separately; the several models of paragraph 1 share its complete quotation. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.Insurance.ClaimAssessmentAndPayment`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ClaimAssessmentAndPayment.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_010/articles/第023条.md`; national coverage registration is in [`data/semantic_coverage/insurance-claim-assessment-payment.json`](../../../../data/semantic_coverage/insurance-claim-assessment-payment.json).

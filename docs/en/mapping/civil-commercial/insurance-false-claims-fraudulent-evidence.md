## Insurance Law Art. 27: False Claims, Intentionally Caused Accidents and Fraudulent Evidence

Article 27 of the PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24) sets out in four paragraphs the consequences of falsely reporting an accident, intentionally causing an accident, using forged or altered evidence, and the duty to return or compensate for any of these acts.

Module `CnLaw.Semantics.CivilCommercial.Insurance.FalseClaimsAndFraud`, namespace `CnLaw.Semantics.CivilCommercial.Insurance.FalseClaimsAndFraud`. It does not duplicate existing `Insurance` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 27(1) (false report) | No insurance accident ∧ falsely claims an accident ∧ claims indemnity or benefit → insurer may rescind and does not refund premium. | `art27_false_accident_claim_iff`, `art27_false_accident_claim_negated_iff`, `art27_false_accident_claim_edges` |
| Art. 27(2) main clause (intentional causation) | Policyholder or insured intentionally causes an insurance accident → insurer may rescind and is not liable for indemnity or benefit. | `art27_intentional_accident_iff`, `art27_intentional_accident_negated_iff`, `art27_intentional_accident_edges` |
| Art. 27(2) proviso (no premium refund and its exception) | Intentionally causes accident ∧ not within Art. 43 → premium is not refunded. | `art27_intentional_accident_no_refund_iff`, `art27_intentional_accident_no_refund_negated_iff`, `art27_intentional_accident_no_refund_edges` |
| Art. 27(3) (forged or altered evidence) | After the accident ∧ uses forged or altered evidence ∧ fabricates cause or exaggerates loss → insurer not liable for the falsely reported part. | `art27_fraudulent_evidence_iff`, `art27_fraudulent_evidence_negated_iff`, `art27_fraudulent_evidence_edges` |
| Art. 27(4) (return or compensation) | Commits any act in the preceding three paragraphs ∧ causes insurer to pay benefits or incur expenses → shall return or compensate. | `art27_return_or_compensate_iff`, `art27_return_or_compensate_negated_iff`, `art27_return_or_compensate_edges` |

**Not included.** Specific findings on absence of accident, false claim, intentional causation, forgery, fabrication or exaggeration, Art. 43 circumstances and expenses are left to external facts or authoritative interpretation; the substance of Art. 43 is not part of this model.

**Usage note.** The paragraphs and clauses are modeled separately; the two models of paragraph 2 share its complete quotation. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.Insurance.FalseClaimsAndFraud`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/FalseClaimsAndFraud.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_010/articles/第027条.md`; national coverage registration is in [`data/semantic_coverage/insurance-false-claims-fraudulent-evidence.json`](../../../../data/semantic_coverage/insurance-false-claims-fraudulent-evidence.json).

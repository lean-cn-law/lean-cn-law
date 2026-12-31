## Insurance Law Art. 31: Persons with Insurable Interest and Contract Invalidity

Article 31 of the PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24) sets out in three paragraphs the four categories of persons in whom the policyholder has an insurable interest, deemed interest where the insured consents, and invalidity of a contract where interest is lacking at formation.

Module `CnLaw.Semantics.CivilCommercial.Insurance.InsuranceInterest`, namespace `CnLaw.Semantics.CivilCommercial.Insurance.InsuranceInterest`. It does not duplicate existing `Insurance` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 31(1) (statutory insurable interest) | Belongs to one of items (1)–(4) → policyholder has an insurable interest in that person. | `art31_statutory_insurance_interest_iff`, `art31_statutory_insurance_interest_negated_iff`, `art31_statutory_insurance_interest_edges` |
| Art. 31(2) (deemed insurable interest) | Insured is outside paragraph 1 ∧ insured consents to the policyholder concluding the contract for them → deemed to have an insurable interest. | `art31_deemed_insurance_interest_iff`, `art31_deemed_insurance_interest_negated_iff`, `art31_deemed_insurance_interest_edges` |
| Art. 31(3) (contract invalidity) | At contract formation ∧ policyholder lacks insurable interest in the insured → contract is void. | `art31_contract_void_for_lack_of_interest_iff`, `art31_contract_void_for_lack_of_interest_negated_iff`, `art31_contract_void_for_lack_of_interest_edges` |

**Not included.** Specific findings on identity relations, consent and the existence of insurable interest are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. Paragraph 1 uses a four-way disjunction for the listed categories; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.Insurance.InsuranceInterest`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module; paragraph 1 quotation verified with the full list); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/InsuranceInterest.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_010/articles/第031条.md`; national coverage registration is in [`data/semantic_coverage/insurance-interest.json`](../../../../data/semantic_coverage/insurance-interest.json).

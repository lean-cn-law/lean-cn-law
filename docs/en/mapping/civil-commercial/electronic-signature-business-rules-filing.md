## Electronic Signature Law Art. 19: Formulation, Publication and Filing of Electronic Certification Business Rules and Their Content

Article 19 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) requires electronic certification service providers to formulate and publish business rules conforming to State regulations and file them with the State Council information industry department, and requires the rules to include scope of liability, operational norms and information security safeguards.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.BusinessRulesAndFiling`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.BusinessRulesAndFiling`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 19(1) (formulation/publication/filing) | Formulate/publish rules per State regulations ∧ file with State Council information industry department → paragraph 1 holds. | `art19_rules_filing_iff`, `art19_rules_filing_negated_iff`, `art19_rules_filing_edges` |
| Art. 19(2) (content) | Include scope of liability ∧ operational norms ∧ information security safeguards → paragraph 2 holds. | `art19_rules_content_iff`, `art19_rules_content_negated_iff`, `art19_rules_content_edges` |

**Not included.** Specific findings on formulation/publication, filing and the three content items are left to external facts or authoritative interpretation; "other matters" is not exhaustive.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.BusinessRulesAndFiling`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/BusinessRulesAndFiling.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; 16/16 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第019条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-business-rules-filing.json`](../../../../data/semantic_coverage/electronic-signature-business-rules-filing.json).

## Insurance Law Art. 28: Definition of Reinsurance and Written Disclosure Duty

Article 28 of the PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24) defines reinsurance and requires the ceding insurer, at the reinsurer's request, to disclose in writing its retained liability and relevant information on the original insurance.

Module `CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceDefinitionAndDisclosure`, namespace `CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceDefinitionAndDisclosure`. It does not duplicate existing `Insurance` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 28(1) (definition of reinsurance) | Insurer transfers the business it underwrote ∧ transfers it partially to other insurers in the form of reinsurance → reinsurance. | `art28_reinsurance_definition_iff`, `art28_reinsurance_definition_negated_iff`, `art28_reinsurance_definition_edges` |
| Art. 28(2) (written disclosure duty) | At the reinsurer's request ∧ ceding insurer discloses in writing its retained liability and original insurance information → paragraph 2 holds. | `art28_reinsurance_disclosure_iff`, `art28_reinsurance_disclosure_negated_iff`, `art28_reinsurance_disclosure_edges` |

**Not included.** Determining the underwritten business, partial transfer by reinsurance, the reinsurer's request and the content of written disclosure is left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceDefinitionAndDisclosure`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ReinsuranceDefinitionAndDisclosure.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_010/articles/第028条.md`; national coverage registration is in [`data/semantic_coverage/insurance-reinsurance-definition-disclosure.json`](../../../../data/semantic_coverage/insurance-reinsurance-definition-disclosure.json).

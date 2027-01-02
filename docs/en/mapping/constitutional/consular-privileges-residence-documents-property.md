## Consular Privileges Regulations Art. 13: Inviolability of Consular Officers' Residence, Documents, Correspondence and Property

Article 13 of the PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30) provides that the residence, documents, correspondence and property of consular officers are inviolable, with property subject to Article 14.

Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.ResidenceDocumentsProperty`, namespace `CnLaw.Semantics.Constitutional.ConsularPrivileges.ResidenceDocumentsProperty`. It does not duplicate existing `ConsularPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 13(1) (residence) | Consular officer's residence inviolable → paragraph 1 holds. | `art13_residence_inviolability_iff`, `art13_residence_inviolability_negated_iff`, `art13_residence_inviolability_edges` |
| Art. 13(2) (documents and correspondence) | Documents and correspondence inviolable → paragraph 2 holds. | `art13_documents_inviolability_iff`, `art13_documents_inviolability_negated_iff`, `art13_documents_inviolability_edges` |
| Art. 13(3) (property) | Property inviolable ∧ no other provision in Art. 14 → paragraph 3 holds. | `art13_property_inviolability_iff`, `art13_property_inviolability_negated_iff`, `art13_property_inviolability_edges` |

**Not included.** Specific findings on residence, documents/correspondence, property and Art. 14 are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately; paragraph 3 combines inviolability with the Art. 14 exception. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.ResidenceDocumentsProperty`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/ResidenceDocumentsProperty.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_019/articles/第013条.md`; national coverage registration is in [`data/semantic_coverage/consular-privileges-residence-documents-property.json`](../../../../data/semantic_coverage/consular-privileges-residence-documents-property.json).

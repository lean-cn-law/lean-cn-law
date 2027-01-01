# Inviolability of consular officers' residence, documents, correspondence and property: Consular Privileges Regulations Art. 13

[中文](../../../topics/constitutional/consular-privileges-residence-documents-property.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/ResidenceDocumentsProperty.lean) · [Mapping shard](../../mapping/constitutional/consular-privileges-residence-documents-property.md)

Article 13 of the Regulations provides that consular officers' residence, documents and correspondence are inviolable, and property is inviolable except as otherwise provided in Article 14.

## Source and scope

- PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on residence, documents/correspondence, property and Art. 14.

## Boundary checked by the model

- **Art. 13(1)**: consular officer's residence is inviolable.
- **Art. 13(2)**: documents and correspondence are inviolable.
- **Art. 13(3)**: property inviolable ∧ no other provision in Art. 14.

## Examples and boundaries

- Single-requirement models hold when established/negated/undetermined; paragraph 3 is a conjunction with exception exclusion.

## Questions for legal review

1. **"Residence"**: whether it covers head's residence and private dwellings.
2. **"As otherwise provided in Art. 14"**: scope of exception.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 13 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.ResidenceDocumentsProperty`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/ResidenceDocumentsProperty.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

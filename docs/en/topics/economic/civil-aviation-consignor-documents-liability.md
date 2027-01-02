# Consignor's duty to provide materials and documents and liability: Civil Aviation Law Art. 126

[中文](../../../topics/economic/civil-aviation-consignor-documents-liability.md) · [Lean model](../../../../CnLaw/Semantics/Economic/CivilAviation/ConsignorDocumentsAndLiability.lean) · [Mapping shard](../../mapping/economic/civil-aviation-consignor-documents-liability.md)

Article 126 of the Civil Aviation Law provides the consignor's duty to provide necessary materials and documents to complete statutory formalities before delivery, liability for loss caused by missing or defective materials, and the exception that the carrier has no duty to inspect them.

## Source and scope

- PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01).
- The paragraphs and clauses are modeled separately; the two sentences of paragraph 1 share the complete quotation of paragraph 1.
- Not included: specific findings on the scope of necessary materials and documents, statutory formalities, loss, fault, and other provisions of law or administrative regulations.

## Boundary checked by the model

- **Art. 126(1) first sentence**: consignor provides necessary materials and documents to complete statutory formalities before delivery.
- **Art. 126(1) second sentence**: (missing ∨ inadequate ∨ non-compliant) ∧ causes loss ∧ not fault of the carrier or its servants or agents.
- **Art. 126(2)**: no other provision of law or administrative regulation ∧ carrier has no inspection duty.

## Examples and boundaries

- First sentence of paragraph 1 and paragraph 2: hold when all conjunctive requirements hold; negated when any is negated.
- Second sentence of paragraph 1: holds where materials are defective, loss occurs and there is no fault on the carrier's side; not established where the carrier's side is at fault.

## Questions for legal review

1. **"Necessary materials and documents"**: scope and timing.
2. **"Fault of the carrier or its servants or agents"**: scope of servants and agents and burden of proof.
3. **"Other provisions of law or administrative regulations"**: special provisions.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 126 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.CivilAviation.ConsignorDocumentsAndLiability`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/ConsignorDocumentsAndLiability.lean --check-downstream`: 16 candidates (16 valid, 0 invalid), 16/16 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

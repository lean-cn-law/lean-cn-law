# Consignor's right of disposal over the cargo: Civil Aviation Law Art. 123

[中文](../../../topics/economic/civil-aviation-consignor-disposal-rights.md) · [Lean model](../../../../CnLaw/Semantics/Economic/CivilAviation/ConsignorDisposalRights.lean) · [Mapping shard](../../mapping/economic/civil-aviation-consignor-disposal-rights.md)

Article 123 of the Civil Aviation Law provides for the consignor's right of disposal where contractual obligations are performed and its proviso, the carrier's duty to give immediate notice of unexecutable instructions, the carrier's liability and recovery where cargo is handled per instruction and causes loss, and the termination and restoration of the consignor's rights once the consignee's rights under Art. 124 begin.

## Source and scope

- PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01).
- The four paragraphs and their clauses are modeled separately; models sharing the complete quotation of one paragraph are noted.
- Not included: specific findings on facts and legal concepts; the specific requirements of Art. 124 are not part of this model.

## Boundary checked by the model

- **Art. 123(1) first part**: performs contractual obligations ∧ exercises an enumerated disposal right.
- **Art. 123(1) proviso**: no loss ∧ pays costs.
- **Art. 123(2)**: instruction cannot be executed ∧ immediate notice.
- **Art. 123(3)**: handles per instruction ∧ does not require document presentation ∧ loss to lawful holder → carrier liability; proviso recovery preserved.
- **Art. 123(4)**: consignee's rights begin ∧ not (refuses acceptance ∨ cannot be contacted) → consignor's rights terminate.

## Examples and boundaries

- Conjunctive models: hold when all requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.
- Paragraph 4: terminates where the consignee's rights begin and no exception applies; negated where any exception holds.

## Questions for legal review

1. **"Instruction cannot be executed" and "immediate notice"**: test and period.
2. **"Lawful holder" and recovery**: scope of compensation and basis of recovery.
3. **Beginning of rights under Art. 124**: relationship with delivery conditions.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 123 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.CivilAviation.ConsignorDisposalRights`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/ConsignorDisposalRights.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

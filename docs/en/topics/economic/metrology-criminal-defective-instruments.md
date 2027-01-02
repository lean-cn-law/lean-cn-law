# Criminal liability for defective measuring instruments causing casualties or major property loss: Metrology Law Art. 28

[中文](../../../topics/economic/metrology-criminal-defective-instruments.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Metrology/CriminalLiabilityForDefectiveInstruments.lean) · [Mapping](../../mapping/economic/metrology-criminal-defective-instruments.md)

Article 28 of the Metrology Law provides: 违反本法规定，制造、修理、销售的计量器具不合格，造成人身伤亡或者重大财产损失的，依照刑法有关规定，对个人或者单位直接责任人员追究刑事责任。

## Sources and scope

- The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26).
- Distinct from the existing `Metrology` modules; no duplication.
- Not covered: specific assessment of violations, nonconformity, casualties/major loss and criminal liability.

## Boundaries proved by the model

- **Article 28**: violates this Law ∧ manufactures, repairs or sells nonconforming measuring instruments ∧ causes personal injury or death or major property loss ∧ criminal liability of directly responsible personnel pursued in accordance with the Criminal Law.

## Examples and boundaries

- Four-way conjunction: all necessary conditions established → established; any element explicitly negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Major property loss”**: monetary threshold.
2. **“Directly responsible personnel”**: individual vs entity liability.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 28 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.Metrology.CriminalLiabilityForDefectiveInstruments` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.CriminalLiabilityForDefectiveInstruments.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

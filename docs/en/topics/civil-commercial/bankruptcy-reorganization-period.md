# Reorganization period: Enterprise Bankruptcy Law Art. 72

[中文](../../../topics/civil-commercial/bankruptcy-reorganization-period.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/ReorganizationPeriod.lean) · [Mapping](../../mapping/civil-commercial/bankruptcy-reorganization-period.md)

Article 72 of the Enterprise Bankruptcy Law provides: 自人民法院裁定债务人重整之日起至重整程序终止，为重整期间。

## Sources and scope

- The Enterprise Bankruptcy Law of the PRC (`cn_03_020`, adopted 2006-08-27, effective 2007-06-01).
- Distinct from the existing `Bankruptcy` modules; no duplication.
- Not covered: specific assessment of the reorganization ruling date and termination date.

## Boundaries proved by the model

- **Article 72**: the period from the date the people's court rules to reorganize the debtor until termination of the reorganization procedure is the reorganization period.

## Examples and boundaries

- Single element: established / negated / undetermined.

## Questions for legal review

1. **“Reorganization period”**: determination of start/end dates and calculation.
2. **“Termination of reorganization procedure”**: termination grounds.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 72 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.ReorganizationPeriod` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.ReorganizationPeriod.lean --check-downstream` generated 2 candidates (2 valid, 0 invalid), killed 2/2 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

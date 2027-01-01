# Punishments divided into principal and supplementary punishments: the binary classification under Criminal Law Art. 32

[中文](../../../topics/criminal/criminal-punishment-classification.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PunishmentClassificationCrime.lean) · [Mapping](../../mapping/criminal/criminal-punishment-classification.md)

Article 32 of the Criminal Law provides: punishments are divided into principal punishments and supplementary punishments.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 32.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “is a principal punishment” and “is a supplementary punishment” (Articles 33 and 34).

## Boundaries proved by the model

- **Article 32 (principal and supplementary punishments)**: is a principal punishment or is a supplementary punishment → Article 32 classification holds.

## Examples and boundaries

- Three-valued “or”: either established → established; both negated → negated; an undetermined element with neither established → undetermined.

## Questions for legal review

1. **“Is a principal punishment” and “is a supplementary punishment”**: interaction with the enumerations in Articles 33 and 34.
2. **Whether principal and supplementary punishments are exhaustive**: Articles 33 and 34 enumerate them expressly.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 32 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PunishmentClassificationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PunishmentClassificationCrime.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

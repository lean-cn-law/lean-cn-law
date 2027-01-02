# Types of supplementary punishments: the three categories under Criminal Law Art. 34

[中文](../../../topics/criminal/criminal-supplementary-punishments.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SupplementaryPunishmentsCrime.lean) · [Mapping](../../mapping/criminal/criminal-supplementary-punishments.md)

Article 34 of the Criminal Law provides: supplementary punishments are: (1) fines; (2) deprivation of political rights; (3) confiscation of property. Supplementary punishments may also be applied independently.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 34.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “fines”, “deprivation of political rights” and “confiscation of property”; permitted independent application of supplementary punishments; Article 35 deportation of foreign offenders; conditions and ranges of each supplementary punishment.

## Boundaries proved by the model

- **Article 34 (types of supplementary punishments)**: belongs to fine, deprivation of political rights or confiscation of property → supplementary punishment.

## Examples and boundaries

- Three-way alternative: any category established → supplementary punishment; all three negated → not; one undetermined with the rest negated → undetermined.

## Questions for legal review

1. **“Supplementary punishments may also be applied independently”**: conditions and limits (not modeled).
2. **Article 35 deportation**: whether it is a supplementary punishment (not modeled).
3. **Conditions and ranges of each supplementary punishment**: left to corresponding modules.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 34 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryPunishmentsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SupplementaryPunishmentsCrime.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

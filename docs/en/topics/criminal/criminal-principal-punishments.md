# Types of principal punishments: the five categories under Criminal Law Art. 33

[中文](../../../topics/criminal/criminal-principal-punishments.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PrincipalPunishmentsCrime.lean) · [Mapping](../../mapping/criminal/criminal-principal-punishments.md)

Article 33 of the Criminal Law provides: principal punishments are: (1) public surveillance; (2) criminal detention; (3) fixed-term imprisonment; (4) life imprisonment; (5) the death penalty.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 33.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “public surveillance”, “criminal detention”, “fixed-term imprisonment”, “life imprisonment” and “the death penalty”; terms, execution and application conditions of each principal punishment.

## Boundaries proved by the model

- **Article 33 (types of principal punishments)**: belongs to public surveillance, criminal detention, fixed-term imprisonment, life imprisonment or the death penalty → principal punishment.

## Examples and boundaries

- Five-way alternative: any category established → principal punishment; all five negated → not; one undetermined with the rest negated → undetermined.

## Questions for legal review

1. **Boundaries among the five principal punishments**: e.g., fixed-term versus life imprisonment.
2. **Restrictions on the death penalty**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 33 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrincipalPunishmentsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrincipalPunishmentsCrime.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

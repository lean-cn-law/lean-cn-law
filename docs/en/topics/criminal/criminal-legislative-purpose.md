# Legislative purpose and basis (declaratory provision): Criminal Law Art. 1

[中文](../../../topics/criminal/criminal-legislative-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/LegislativePurposeCrime.lean) · [Mapping](../../mapping/criminal/criminal-legislative-purpose.md)

Article 1 of the Criminal Law provides: in order to punish crime and protect the people, and in accordance with the Constitution, and in the light of the concrete experience and actual conditions of our country in fighting crime, this Law is formulated.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 1.
- Distinct from the existing modules; no duplication.
- Not covered: conviction or sentencing consequences; the interpretive assessment of “punish crime”, “protect the people”, “in accordance with the Constitution” and “concrete experience and actual conditions”; Article 2 (task), Articles 3–5 (basic principles) and specific provisions.

## Boundaries proved by the model

- **Article 1 (legislative purpose and basis, declaratory)**: punish crime ∧ protect the people ∧ based on the Constitution ∧ combining concrete experience and actual conditions → Article 1 purpose and basis requirement satisfied.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **Whether a declaratory provision is suitable for conjunctive modeling**: left to legal review.
2. **“Punish crime” and “protect the people”**: interpretive content.
3. **“In the light of concrete experience and actual conditions”**: assessment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 1 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LegislativePurposeCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.LegislativePurposeCrime.lean --check-downstream` generated 13 candidates (13 valid, 0 invalid), killed 13/13 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

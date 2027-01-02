# Tasks of the criminal law (declaratory provision): Criminal Law Art. 2

[中文](../../../topics/criminal/criminal-law-tasks.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CriminalLawTasksCrime.lean) · [Mapping](../../mapping/criminal/criminal-law-tasks.md)

Article 2 of the Criminal Law provides: 中华人民共和国刑法的任务，是用刑罚同一切犯罪行为作斗争，以保卫国家安全，保卫人民民主专政的政权和社会主义制度，保护国有财产和劳动群众集体所有的财产，保护公民私人所有的财产，保护公民的人身权利、民主权利和其他权利，维护社会秩序、经济秩序，保障社会主义建设事业的顺利进行。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 2.
- Distinct from the existing modules; no duplication.
- Not covered: conviction or sentencing consequences; the interpretive assessment of the tasks; Article 1 (legislative purpose), Articles 3–5 (basic principles) and specific provisions.

## Boundaries proved by the model

- **Article 2 (tasks of the criminal law, declaratory)**: fight all crimes with punishment ∧ safeguard national security ∧ safeguard the people's democratic dictatorship and socialist system ∧ protect State and collective property ∧ protect citizens' private property ∧ protect citizens' personal, democratic and other rights ∧ maintain social and economic order ∧ safeguard socialist construction → Article 2 tasks requirement satisfied.

## Examples and boundaries

- Eight-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **Whether a declaratory provision is suitable for conjunctive modeling**: left to legal review.
2. **The tasks**: interpretive content.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 2 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CriminalLawTasksCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.CriminalLawTasksCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

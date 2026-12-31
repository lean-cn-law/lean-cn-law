# Illegally collecting human genetic resources or smuggling human genetic resource materials: Criminal Law Art. 334-1

[中文](../../../topics/criminal/criminal-human-genetic-resources.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/HumanGeneticResourcesCrime.lean) · [Mapping](../../mapping/criminal/criminal-human-genetic-resources.md)

Article 334-1 of the Criminal Law provides: 违反国家有关规定，非法采集我国人类遗传资源或者非法运送、邮寄、携带我国人类遗传资源材料出境，危害公众健康或者社会公共利益，情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 334-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “violating State regulations”, “collecting China's human genetic resources or transporting/mailing/carrying materials out of China”, “endangering public health or public interest”, “serious circumstances” and “especially serious circumstances”; sentencing discretion; criminal detention and public surveillance.

## Boundaries proved by the model

- **Article 334-1 (elements)**: four-way conjunction.
- **Article 334-1 (two penalty tiers)**: basic and especially serious tiers are exclusive.
- **Article 334-1 fixed-term bounds**: basic 6–36 months; aggravated 36–84 months.

## Examples and boundaries

- Month bounds: 5/6/36/37 for 6–36; 35/36/84/85 for 36–84.

## Questions for legal review

1. **“Human genetic resources” and “materials”**: scope.
2. **“Violating State regulations”**: scope of norms.
3. **“Endangering public health or public interest”**: assessment.
4. **“Serious” and “especially serious circumstances”**: assessment standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 334-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HumanGeneticResourcesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.HumanGeneticResourcesCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

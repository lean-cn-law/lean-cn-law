# Illegally implanting gene-edited or cloned embryos: Criminal Law Art. 336-1

[中文](../../../topics/criminal/criminal-gene-edited-embryos.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/GeneEditedEmbryosCrime.lean) · [Mapping](../../mapping/criminal/criminal-gene-edited-embryos.md)

Article 336-1 of the Criminal Law provides: 将基因编辑、克隆的人类胚胎植入人体或者动物体内，或者将基因编辑、克隆的动物胚胎植入人体内，情节严重的，处三年以下有期徒刑或者拘役，并处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 336-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “human embryo”, “animal embryo”, “implanting into a human or animal body”, “serious circumstances” and “especially serious circumstances”; sentencing discretion; criminal detention.

## Boundaries proved by the model

- **Article 336-1 (elements)**: two-way conjunction.
- **Article 336-1 (two penalty tiers)**: basic and especially serious tiers are exclusive.
- **Article 336-1 fixed-term bounds**: basic 6–36 months; aggravated 36–84 months.

## Examples and boundaries

- Month bounds: 5/6/36/37 for 6–36; 35/36/84/85 for 36–84.

## Questions for legal review

1. **“Human embryo” and “animal embryo”**: scope.
2. **“Implanting into a human or animal body”**: forms of conduct.
3. **“Serious” and “especially serious circumstances”**: assessment standards.
4. **Interaction with research ethics norms**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 336-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GeneEditedEmbryosCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.GeneEditedEmbryosCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

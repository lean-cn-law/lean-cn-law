# Infringing the reputation or honor of heroes and martyrs: Criminal Law Art. 299-1

[中文](../../../topics/criminal/criminal-hero-martyrs-reputation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/HeroMartyrsReputationCrime.lean) · [Mapping](../../mapping/criminal/criminal-hero-martyrs-reputation.md)

Article 299-1 of the Criminal Law provides: 侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉，损害社会公共利益，情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 299-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “insulting, defaming or otherwise infringing the reputation or honor of heroes and martyrs”, “heroes and martyrs”, “harming public interest” and “serious circumstances”; sentencing discretion; criminal detention, public surveillance and deprivation of political rights.

## Boundaries proved by the model

- **Article 299-1 (elements)**: insults, defames or otherwise infringes the reputation or honor of heroes and martyrs ∧ harms public interest ∧ serious circumstances → elements established.
- **Article 299-1 fixed-term bounds**: up to three years = 6–36 months.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Heroes and martyrs”**: scope.
2. **“Insulting, defaming or otherwise infringing”**: forms of conduct.
3. **“Harming public interest”**: assessment.
4. **“Serious circumstances”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 299-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HeroMartyrsReputationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.HeroMartyrsReputationCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

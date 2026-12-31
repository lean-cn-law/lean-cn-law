# Illegally introducing, releasing or discarding invasive alien species: Criminal Law Art. 344-1

[中文](../../../topics/criminal/criminal-invasive-species.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/InvasiveSpeciesCrime.lean) · [Mapping](../../mapping/criminal/criminal-invasive-species.md)

Article 344-1 of the Criminal Law provides: 违反国家规定，非法引进、释放或者丢弃外来入侵物种，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 344-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “violating State regulations”, “invasive alien species”, “introducing, releasing or discarding” and “serious circumstances”; sentencing discretion; criminal detention.

## Boundaries proved by the model

- **Article 344-1 (elements)**: violates State regulations ∧ illegally introduces, releases or discards invasive alien species ∧ serious circumstances → elements established.
- **Article 344-1 fixed-term bounds**: up to three years = 6–36 months.

## Examples and boundaries

- Three-way conjunction; month bounds 5/6/36/37.

## Questions for legal review

1. **“Invasive alien species”**: catalogue scope.
2. **“Introducing, releasing or discarding”**: forms of conduct.
3. **“Serious circumstances”**: the assessment standard.
4. **“Violating State regulations”**: scope of norms.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 344-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InvasiveSpeciesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.InvasiveSpeciesCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

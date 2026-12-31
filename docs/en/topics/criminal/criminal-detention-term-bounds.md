# Term of criminal detention: closed-interval verification of Criminal Law Art. 42

[中文](../../../topics/criminal/criminal-detention-term-bounds.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DetentionTermBoundsCrime.lean) · [Mapping](../../mapping/criminal/criminal-detention-term-bounds.md)

Article 42 of the Criminal Law provides: the term of criminal detention is one month or more but six months or less.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 42; supporting source is Article 99 (above, below and within include the number itself).
- Distinct from the existing general-part modules; no duplication.
- Not covered: announcing the detention term and credit computation, Article 43 execution, Article 44 term credit, Article 69 detention term under combined punishment.

## Boundaries proved by the model

- **Article 42 (term of criminal detention)**: detention term in months must be between 1 and 6 (inclusive, Article 99).

## Examples and boundaries

- Month bounds: 0 months negated, 1 and 6 months established, 7 months negated.

## Questions for legal review

1. **Detention term credit**: interaction with Article 44 one-day-for-one-day credit (not modeled).
2. **Combined punishment**: Article 69 limits on detention (not modeled).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 42 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DetentionTermBoundsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DetentionTermBoundsCrime.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

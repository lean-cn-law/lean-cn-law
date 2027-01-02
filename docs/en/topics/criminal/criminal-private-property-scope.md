# Scope of property privately owned by citizens: the four categories under Criminal Law Art. 92

[中文](../../../topics/criminal/criminal-private-property-scope.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PrivatePropertyScopeCrime.lean) · [Mapping](../../mapping/criminal/criminal-private-property-scope.md)

Article 92 of the Criminal Law provides: “property privately owned by citizens” as used in this Law means: (1) citizens' lawful income, savings, houses and other means of livelihood; (2) means of production lawfully owned by individuals or households; (3) lawful property of self-employed persons and private enterprises; (4) shares, stocks, bonds and other property lawfully owned by individuals.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 92.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “lawful income, savings, houses and other means of livelihood”, “means of production lawfully owned by individuals or households”, “lawful property of self-employed persons and private enterprises” and “shares, stocks, bonds and other property lawfully owned by individuals”; factual determinations of ownership; the Article 91 scope of public property.

## Boundaries proved by the model

- **Article 92 (private property scope)**: belongs to one of items (1)–(4) → property privately owned by citizens.

## Examples and boundaries

- Four-way alternative: any item established → private property; all four negated → not; one undetermined with the rest negated → undetermined.

## Questions for legal review

1. **“Other means of livelihood” and “other property”**: scope.
2. **“Lawful property of self-employed persons and private enterprises”**: scope.
3. **“Lawfully owned by individuals”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 92 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrivatePropertyScopeCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrivatePropertyScopeCrime.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

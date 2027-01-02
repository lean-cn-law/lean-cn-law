# Scope of public property: Criminal Law Art. 91

[中文](../../../topics/criminal/criminal-public-property-definition.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PublicPropertyDefinitionCrime.lean) · [Mapping](../../mapping/criminal/criminal-public-property-definition.md)

Article 91 of the Criminal Law provides: “public property” as used in this Law means: (1) property owned by the State; (2) property owned collectively by the working people; (3) property donated for poverty alleviation and other public welfare undertakings, or special funds. Private property managed, used or transported by State organs, State-owned companies, enterprises, collective enterprises or people's organizations is treated as public property.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 91.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “property owned by the State”, “property owned collectively by the working people”, “property donated for poverty alleviation and other public welfare undertakings or special funds” and “managed, used or transported”; factual determinations of ownership; the Article 92 scope of private property.

## Boundaries proved by the model

- **Article 91 para. 1 (scope)**: State-owned property ∨ collectively owned property ∨ property donated for poverty alleviation and other public welfare undertakings or special funds → public property.
- **Article 91 para. 2 (deemed public property)**: private property ∧ managed, used or transported by State organs, State-owned companies, enterprises, collective enterprises or people's organizations → treated as public property.

## Examples and boundaries

- Para. 1: any of the three categories established → public property; all three negated → not; one undetermined with the rest negated → undetermined.
- Para. 2: both elements established → treated as public property; any element negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Property owned by the State” and “property owned collectively by the working people”**: scope.
2. **“Property donated for poverty alleviation and other public welfare undertakings or special funds”**: scope.
3. **“Managed, used or transported”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 91 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicPropertyDefinitionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicPropertyDefinitionCrime.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

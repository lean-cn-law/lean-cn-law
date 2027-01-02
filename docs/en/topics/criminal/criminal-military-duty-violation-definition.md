# Definition of crimes of servicemen's transgression of duties: the three elements under Criminal Law Art. 420

[中文](../../../topics/criminal/criminal-military-duty-violation-definition.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryDutyViolationDefinitionCrime.lean) · [Mapping](../../mapping/criminal/criminal-military-duty-violation-definition.md)

Article 420 of the Criminal Law provides: an act of a serviceman who transgresses his duties, endangers the State's military interests, and is punishable by criminal penalty according to law is a crime of servicemen's transgression of duties.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 420.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “serviceman”, “transgresses duties”, “endangers the State's military interests” and “punishable by criminal penalty according to law”; the elements of the specific crimes in this Chapter (Articles 421 to 451).

## Boundaries proved by the model

- **Article 420 (definition)**: serviceman transgresses duties ∧ endangers the State's military interests ∧ punishable by law → crime of servicemen's transgression of duties.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Serviceman”**: scope (including reservists, etc.).
2. **“Transgresses duties”**: source and scope of duties.
3. **“Endangers the State's military interests”**: the assessment standard.
4. **Interaction with the specific crimes in this Chapter**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 420 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryDutyViolationDefinitionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryDutyViolationDefinitionCrime.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

# Harbouring military deserters in wartime: elements and fixed-term bounds under Criminal Law Art. 379

[中文](../../../topics/criminal/criminal-wartime-harboring-deserter.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeHarboringDeserterCrime.lean) · [Mapping](../../mapping/criminal/criminal-wartime-harboring-deserter.md)

Article 379 of the Criminal Law provides: in wartime, knowingly providing a shelter or property to military personnel who have left their units, if the circumstances are serious — up to three years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 379; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter (including Article 373 on employing deserters); no duplication.
- Not covered: the assessment of “wartime”, “knowingly”, “military personnel who have left their units”, “shelter”, “property” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 379 (elements)**: knowingly identifies a military deserter ∧ (provides a shelter ∨ property in wartime) ∧ serious circumstances → elements established.
- **Article 379 fixed-term bounds**: up to three years = 6–36 months (criminal detention not modeled).

## Examples and boundaries

- Conjunction plus alternative: knowingly and either shelter or property provided with serious circumstances → established; not knowing → negated; both forms of providing negated → negated; serious circumstances negated → negated; where knowledge and serious circumstances both hold, one form undetermined and the other established → established; one form undetermined and the other negated → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Wartime”**: start, end and assessment (interaction with Article 451 “wartime as used in this chapter”).
2. **“Military personnel who have left their units”**: the assessment standard.
3. **“Shelter” and “property”**: scope.
4. **“Serious circumstances”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 379 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeHarboringDeserterCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeHarboringDeserterCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

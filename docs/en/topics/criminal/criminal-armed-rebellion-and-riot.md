# Armed rebellion or riot: elements and fixed-term bounds under Criminal Law Art. 104

[中文](../../../topics/criminal/criminal-armed-rebellion-and-riot.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ArmedRebellionAndRiotCrime.lean) · [Mapping](../../mapping/criminal/criminal-armed-rebellion-and-riot.md)

Article 104 of the Criminal Law provides: organizing, planning or carrying out armed rebellion or armed riot — ringleaders or persons with major crimes: life imprisonment or ten years or more; active participants: three to ten years; other participants: up to three years, criminal detention, public surveillance or deprivation of political rights. Instigating, coercing, enticing or buying State organ personnel, armed forces personnel, people's police or militia to carry out armed rebellion or armed riot is punished more severely under the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 104; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “organizing, planning or implementing”, “armed rebellion or armed riot”, “instigating, coercing, enticing or buying” and “State organ personnel, armed forces personnel, people's police or militia”; life imprisonment, criminal detention, public surveillance and deprivation of political rights; the extent of “more severely” in para. 2; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 104 para. 1 (elements)**: organizes, plans or implements ∧ armed rebellion or armed riot → elements established.
- **Article 104 para. 2 (elements)**: instigates, coerces, entices or buys State organ personnel, armed forces personnel, people's police or militia ∧ conducts armed rebellion or armed riot → punished more severely under the preceding paragraph.
- **Article 104 fixed-term bounds**: ringleader tier ten years or more, capped at fifteen years by Article 45 = 120–180 months; active-participant tier three to ten years = 36–120 months; other-participant tier up to three years = 6–36 months.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Month bounds: in the 120–180 tier, 119 negated, 120 and 180 established, 181 negated; in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated; in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Organizing, planning or implementing”**: forms of conduct.
2. **“Armed rebellion or armed riot”**: the assessment standard.
3. **Classification of the three participant categories and the extent of “more severely”**: not in the sentencing part of this model.
4. **Application of life imprisonment, criminal detention, public surveillance, deprivation of political rights**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 104 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ArmedRebellionAndRiotCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ArmedRebellionAndRiotCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

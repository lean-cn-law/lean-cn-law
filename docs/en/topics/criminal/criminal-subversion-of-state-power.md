# Subverting State power and inciting subversion of State power: elements and fixed-term bounds under Criminal Law Art. 105

[中文](../../../topics/criminal/criminal-subversion-of-state-power.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SubversionOfStatePowerCrime.lean) · [Mapping](../../mapping/criminal/criminal-subversion-of-state-power.md)

Article 105 of the Criminal Law provides: organizing, planning or implementing the subversion of State power or the overthrow of the socialist system — ringleaders or persons with major crimes: life imprisonment or ten years or more; active participants: three to ten years; other participants: up to three years, criminal detention, public surveillance or deprivation of political rights. Inciting, by rumor, slander or other means, the subversion of State power or the overthrow of the socialist system: up to five years, criminal detention, public surveillance or deprivation of political rights; ringleaders or persons with major crimes: five years or more.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 105; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “organizing, planning or implementing”, “subverting State power or overthrowing the socialist system”, “rumor, slander or other means”, “inciting”, “ringleaders or persons with major crimes”, “active participants” and “other participants”; life imprisonment, criminal detention, public surveillance and deprivation of political rights; exclusive tier selection; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 105 para. 1 (elements)**: organizes, plans or implements ∧ subverts State power or overthrows the socialist system → elements established.
- **Article 105 para. 2 (elements)**: uses rumor, slander or other means ∧ incites subversion of State power or overthrow of the socialist system → elements established.
- **Article 105 fixed-term bounds**: para. 1 ringleader tier 120–180 months; active-participant tier 36–120 months; other-participant tier 6–36 months; para. 2 basic tier 6–60 months; ringleader tier 60–180 months.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Month bounds: in the 120–180 tier, 119 negated, 120 and 180 established, 181 negated; in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated; in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.

## Questions for legal review

1. **“Subverting State power or overthrowing the socialist system”**: the assessment standard.
2. **“Rumor, slander or other means” and “inciting”**: forms of conduct.
3. **Classification of the three participant categories and tier exclusivity**: not in the sentencing part of this model.
4. **Application of life imprisonment, criminal detention, public surveillance, deprivation of political rights**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 105 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SubversionOfStatePowerCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SubversionOfStatePowerCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

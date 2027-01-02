# Gathering a crowd to assault military restricted zones, to disturb military administrative zones: elements and fixed-term bounds under Criminal Law Art. 371

[中文](../../../topics/criminal/criminal-military-zone-disorder.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryZoneDisorderCrime.lean) · [Mapping](../../mapping/criminal/criminal-military-zone-disorder.md)

Article 371 of the Criminal Law has two paragraphs: paragraph 1 — gathering a crowd to assault a military restricted zone, seriously disturbing the order of the military restricted zone: for ringleaders, five to ten years; for other active participants, up to five years, criminal detention, public surveillance or deprivation of political rights. Paragraph 2 — gathering a crowd to disturb the order of a military administrative zone, if the circumstances are serious, making it impossible to carry on the work of the military administrative zone and causing serious losses: for ringleaders, three to seven years; for other active participants, up to three years, criminal detention, public surveillance or deprivation of political rights.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 371; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “military restricted zone”, “military administrative zone”, “ringleaders”, “other active participants”, “serious circumstances” and “serious losses”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention, public surveillance and deprivation of political rights.

## Boundaries proved by the model

- **Article 371 para. 1 (elements)**: gathers a crowd to assault a military restricted zone ∧ seriously disturbs the order of the military restricted zone → elements established.
- **Article 371 para. 1 fixed-term bounds**: ringleaders five to ten years = 60–120 months; other active participants up to five years = 6–60 months.
- **Article 371 para. 2 (elements)**: gathers a crowd to disturb the order of a military administrative zone ∧ serious circumstances ∧ makes the work of the military administrative zone impossible ∧ causes serious losses → elements established.
- **Article 371 para. 2 fixed-term bounds**: ringleaders three to seven years = 36–84 months; other active participants up to three years = 6–36 months.

## Examples and boundaries

- Para. 1 two-way conjunction / para. 2 four-way conjunction: any element negated → negated; an undetermined element → undetermined; all established → established.
- Month bounds: in the 60–120 tier, 59 negated, 60 and 120 established, 121 negated; in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated; in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated.
- Role distinction: the elements are the same for ringleaders and other active participants in both paragraphs, but fixed-term bounds differ (para. 1: 60–120 vs. 6–60; para. 2: 36–84 vs. 6–36).

## Questions for legal review

1. **“Military restricted zone” and “military administrative zone”**: scope and basis of designation.
2. **“Ringleaders” and “other active participants”**: the standard and distinction between the two roles.
3. **“Serious circumstances” and “serious losses”**: the assessment standard in para. 2.
4. **“Seriously disturbs the order of the military restricted zone”** in para. 1: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 371 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryZoneDisorderCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryZoneDisorderCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

# Gathering a crowd to disturb social order, to assault state organs, etc.: elements and fixed-term bounds under Criminal Law Art. 290

[中文](../../../topics/criminal/criminal-gathering-to-disturb-order.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/GatheringToDisturbOrderCrime.lean) · [Mapping](../../mapping/criminal/criminal-gathering-to-disturb-order.md)

Article 290 of the Criminal Law has four paragraphs: paragraph 1 — gathering a crowd to disturb social order, if the circumstances are serious, making it impossible to carry on work, production, business, teaching, scientific research or medical treatment and causing serious losses: for the ringleaders, three to seven years; for other active participants, up to three years, criminal detention, public surveillance or deprivation of political rights. Paragraph 2 — gathering a crowd to assault state organs, making it impossible to carry on the work of the state organs and causing serious losses: for the ringleaders, five to ten years; for other active participants, up to five years, criminal detention, public surveillance or deprivation of political rights. Paragraph 3 — repeatedly disturbing the work order of state organs, refusing to mend one's ways after administrative punishment and causing serious consequences: up to three years, criminal detention or public surveillance. Paragraph 4 — repeatedly organizing or funding others to gather illegally and disturbing social order, if the circumstances are serious: punished according to the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 290; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “ringleaders”, “other active participants”, “serious circumstances”, “repeatedly”, “organize or fund”, “illegal gathering”, “serious losses” and “refusing to mend one's ways after administrative punishment”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention, public surveillance and deprivation of political rights.

## Boundaries proved by the model

- **Article 290 para. 1 (elements)**: gathers a crowd to disturb social order ∧ serious circumstances ∧ makes work, production, business, teaching, scientific research or medical treatment impossible ∧ causes serious losses → elements established.
- **Article 290 para. 1 fixed-term bounds**: ringleaders three to seven years = 36–84 months; other active participants up to three years = 6–36 months.
- **Article 290 para. 2 (elements)**: gathers a crowd to assault state organs ∧ makes the work of state organs impossible ∧ causes serious losses → elements established.
- **Article 290 para. 2 fixed-term bounds**: ringleaders five to ten years = 60–120 months; other active participants up to five years = 6–60 months.
- **Article 290 para. 3 (elements)**: repeatedly disturbs the work order of state organs ∧ fails to mend one's ways after administrative punishment ∧ causes serious consequences → elements established.
- **Article 290 para. 3 fixed-term bounds**: up to three years = 6–36 months.
- **Article 290 para. 4 (elements)**: repeatedly organizes or funds others to gather illegally ∧ disturbs social order ∧ serious circumstances → elements established.
- **Article 290 para. 4 fixed-term bounds**: punished according to the preceding paragraph (para. 3) = 6–36 months.

## Examples and boundaries

- Four-way conjunction: when any element is established and another is negated → negated; with an undetermined element → undetermined; all established → established.
- Three-way conjunction: same pattern; any element negated → negated; an undetermined element → undetermined; all established → established.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated; in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–120 tier, 59 negated, 60 and 120 established, 121 negated.
- Role distinction: the elements are the same for ringleaders and other active participants, but the fixed-term bounds differ (para. 1: 36–84 vs. 6–36; para. 2: 60–120 vs. 6–60); the role determination is external.

## Questions for legal review

1. **“Ringleaders” and “other active participants”**: the standard and distinction between the two roles.
2. **“Serious circumstances”**: the assessment standard for paras. 1 and 4.
3. **“Repeatedly”**: the number threshold in paras. 3 and 4.
4. **“Illegal gathering”**: the assessment standard in para. 4.
5. **“Punished according to the preceding paragraph”**: whether para. 4 incorporates only the penalty of para. 3 or also its elements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 290 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GatheringToDisturbOrderCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/GatheringToDisturbOrderCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

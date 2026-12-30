# Refusing or evading call-up or military training in wartime; refusing or evading military service in wartime: elements and fixed-term bounds under Criminal Law Art. 376

[中文](../../../topics/criminal/criminal-war-time-draft-evasion.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeDraftEvasionCrime.lean) · [Mapping](../../mapping/criminal/criminal-war-time-draft-evasion.md)

Article 376 of the Criminal Law has two paragraphs: paragraph 1 — reserve personnel refusing or evading call-up or military training in wartime, if the circumstances are serious: up to three years or criminal detention. Paragraph 2 — a citizen refusing or evading military service in wartime, if the circumstances are serious: up to two years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 376; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter (including Article 371 on military zones and Article 373 on inciting desertion); no duplication.
- Not covered: the assessment of “reserve personnel”, “wartime”, “call-up”, “military training”, “military service” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 376 para. 1 (elements)**: reserve personnel ∧ refuses or evades call-up or military training in wartime ∧ serious circumstances → elements established.
- **Article 376 para. 1 fixed-term bounds**: up to three years = 6–36 months.
- **Article 376 para. 2 (elements)**: citizen ∧ refuses or evades military service in wartime ∧ serious circumstances → elements established.
- **Article 376 para. 2 fixed-term bounds**: up to two years = 6–24 months.

## Examples and boundaries

- Both paragraphs are three-way conjunctions: any element negated → negated; an undetermined element → undetermined; all established → established.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 6–24 tier, 5 negated, 6 and 24 established, 25 negated.

## Questions for legal review

1. **“Reserve personnel”**: scope and assessment.
2. **“Wartime”**: start, end and assessment (interaction with Article 451 “wartime as used in this chapter”).
3. **“Call-up”, “military training”, “military service”**: scope of conduct and forms of refusal or evasion.
4. **“Serious circumstances”**: the standard for both paragraphs.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 376 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeDraftEvasionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeDraftEvasionCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

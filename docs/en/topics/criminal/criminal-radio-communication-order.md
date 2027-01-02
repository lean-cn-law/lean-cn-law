# Disrupting the order of radio communication management: elements, two penalty tiers and unit crime under Criminal Law Art. 288

[中文](../../../topics/criminal/criminal-radio-communication-order.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/RadioCommunicationOrderCrime.lean) · [Mapping](../../mapping/criminal/criminal-radio-communication-order.md)

Article 288 of the Criminal Law provides: violating state regulations by setting up or using a radio station without authorization, or using radio frequencies without authorization, thereby disrupting the order of radio communications, under serious circumstances — up to three years, criminal detention or public surveillance, and a fine or a fine alone; where the circumstances are especially serious — three to seven years and a fine. Where a unit commits the offence of the preceding paragraph, the unit is fined and its directly responsible persons in charge and other directly responsible persons are punished under the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 288; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “violates state regulations”, “sets up or uses a radio station without authorization”, “uses radio frequencies without authorization”, “disrupts the order of radio communications”, “serious circumstances”, “especially serious circumstances”, “unit”, “directly responsible persons in charge and other directly responsible persons”; fine amounts; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 288(1) (elements)**: violates state regulations ∧ (sets up or uses a radio station without authorization ∨ uses radio frequencies without authorization) ∧ disrupts the order of radio communications ∧ serious circumstances → elements established.
- **Article 288(1) two penalty tiers**: basic tier (up to three years, criminal detention or public surveillance) and aggravated tier for especially serious circumstances (three to seven years), mutually exclusive. In the basic tier a fine may be imposed alone or in addition to a principal penalty. The aggravated tier requires a fine in addition to imprisonment. The model selects the tier only.
- **Fixed-term months**: basic tier 6–36 months; aggravated tier 36–84 months.
- **Article 288(2) (unit crime)**: unit ∧ commits the paragraph 1 offence → the unit is fined and the directly responsible persons are punished under paragraph 1.

## Examples and boundaries

- Violates state regulations + sets up a radio station without authorization (frequency negated) + disrupts order + serious circumstances → established; uses radio frequencies without authorization (station negated) → established; violates state regulations negated → negated; both conducts negated → negated; any other element negated → negated; violation of state regulations undetermined with all other elements established → undetermined. If the other requirements are met, either established act suffices even if the other act is undetermined.
- Tier selection: especially serious circumstances negated → basic tier; especially serious circumstances established → aggravated tier; elements negated → neither tier applies.
- Month bounds: basic tier 5 negated, 6 and 36 established, 37 negated; aggravated tier 35 negated, 36 and 84 established, 85 negated.
- Paragraph 2: unit + commits paragraph 1 offence → established; either negated → negated.

## Questions for legal review

1. **“Violates state regulations” and “without authorization”**: the scope of state regulations; the assessment of unauthorized conduct.
2. **“Disrupts the order of radio communications”, “serious circumstances” and “especially serious circumstances”**: the assessment standards (including quantitative standards in judicial interpretations).
3. **Paragraph 2**: unit crime and identifying directly responsible persons; fine amounts.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 288 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RadioCommunicationOrderCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RadioCommunicationOrderCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

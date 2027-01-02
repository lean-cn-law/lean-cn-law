# Refusing military expropriation or requisition in wartime: elements and fixed-term bounds under Criminal Law Art. 381

[中文](../../../topics/criminal/criminal-wartime-expropriation-refusal.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeExpropriationRefusalCrime.lean) · [Mapping](../../mapping/criminal/criminal-wartime-expropriation-refusal.md)

Article 381 of the Criminal Law provides: in wartime refusing military expropriation or requisition, if the circumstances are serious — up to three years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 381; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Article 381 falls in Chapter VII of the Special Provisions (Crimes Endangering National Defense Interests). The imported [`art381RefuseRequisitionModel`](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/NationalSecurityDefenseAndMilitaryDuty.lean) checks wartime separately and returns a combined 0–36 month band that includes criminal detention. The [coverage file](../../../../data/semantic_coverage/criminal-national-security-defense-military-duty.json) lists the joint theorem `art377_and_art381_wartime_only_gates_iff` under Article 377. This module distinguishes the two wartime refusals in three-valued logic and checks the 6–36 month range for fixed-term imprisonment alone.
- Not covered: the assessment of “wartime”, “military expropriation”, “military requisition”, “refuses” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 381 (elements)**: (refuses military expropriation in wartime ∨ refuses military requisition in wartime) ∧ serious circumstances → elements established.
- **Article 381 fixed-term bounds**: up to three years = 6–36 months (criminal detention not modeled).

## Examples and boundaries

- `art381_elements_iff_existing_band` uses the same wartime status for both refusals and combines the two refusals for the existing model. If wartime and seriousness are established but one refusal is negated and the other is undetermined, the result here is `.undetermined`. If both are negated it is `.negated`. The existing model gives `none` in both cases.
- Alternative plus conjunction: either act established with serious circumstances → established; both acts negated → negated; serious circumstances negated → negated; acts undetermined with serious circumstances established → undetermined; one act established with serious circumstances undetermined → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Wartime”**: start, end and assessment (interaction with Article 451 “wartime as used in this chapter”).
2. **“Military expropriation” and “military requisition”**: distinction and scope.
3. **“Refuses”**: forms of conduct.
4. **“Serious circumstances”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 381 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeExpropriationRefusalCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` is checked in CI.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeExpropriationRefusalCrime.lean --check-downstream` generated 23 candidates (23 valid, 0 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

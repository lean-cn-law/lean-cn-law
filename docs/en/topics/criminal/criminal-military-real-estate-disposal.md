# Unauthorized sale or transfer of military real estate: elements and fixed-term bounds under Criminal Law Art. 442

[中文](../../../topics/criminal/criminal-military-real-estate-disposal.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryRealEstateDisposalCrime.lean) · [Mapping](../../mapping/criminal/criminal-military-real-estate-disposal.md)

Article 442 of the Criminal Law provides: violating regulations by selling or transferring military real estate without authorization, if the circumstances are serious — for the directly responsible persons, up to three years or criminal detention; if the circumstances are especially serious: three to ten years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 442; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “regulations”, “military real estate”, “selling without authorization”, “transferring without authorization”, “serious circumstances”, “especially serious circumstances” and “directly responsible persons”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 442 (elements)**: violates regulations ∧ (sells ∨ transfers military real estate without authorization) ∧ serious circumstances → elements established (punishable subject: directly responsible persons).
- **Article 442 (two penalty tiers)**: elements established and not especially serious circumstances → basic tier; elements established and especially serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 442 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to ten years = 36–120 months.

## Examples and boundaries

- Conjunction plus alternative: where violation of regulations and serious circumstances both hold, at least one of sale or transfer established → established; violation or serious circumstances negated, or both sale and transfer negated → negated; where violation and serious circumstances both hold, one act undetermined and the other established → established, one act undetermined and the other negated → undetermined.
- Exclusivity: when elements are established and especially serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated.

## Questions for legal review

1. **“Military real estate”**: scope.
2. **“Selling without authorization” and “transferring without authorization”**: forms of conduct and approval requirements.
3. **“Serious circumstances” and “especially serious circumstances”**: the assessment standard.
4. **“Directly responsible persons”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 442 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryRealEstateDisposalCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryRealEstateDisposalCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

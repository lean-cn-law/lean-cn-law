# Illegally fishing aquatic products: elements and fixed-term bounds under Criminal Law Art. 340

[中文](../../../topics/criminal/criminal-aquatic-resource-fishing.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AquaticResourceFishingCrime.lean) · [Mapping](../../mapping/criminal/criminal-aquatic-resource-fishing.md)

Article 340 of the Criminal Law provides: violating regulations on the protection of aquatic resources, fishing aquatic products in a closed fishing area, during a closed fishing season, or with prohibited tools or methods, if the circumstances are serious — up to three years, criminal detention, public surveillance or a fine.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 340; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “aquatic resource protection regulations”, “closed fishing area”, “closed fishing season”, “prohibited tools or methods”, “aquatic products” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention, public surveillance and fines.

## Boundaries proved by the model

- **Article 340 (elements)**: violates aquatic resource protection regulations ∧ (fishes in a closed area ∨ closed season ∨ with prohibited tools or methods) ∧ serious circumstances → elements established.
- **Article 340 fixed-term bounds**: up to three years = 6–36 months (criminal detention, public surveillance and fines not modeled).

## Examples and boundaries

- Three-way conjunction plus alternative: violation, any fishing circumstance and serious circumstances all present → established; violation or serious circumstances negated → negated; violation present but closed area, closed season and prohibited tools/methods all negated → negated; violation present with serious circumstances undetermined → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Aquatic resource protection regulations”**: scope (statutes, administrative regulations, etc.).
2. **“Closed fishing area”, “closed fishing season”, “prohibited tools or methods”**: the basis of determination and manner of publication.
3. **“Serious circumstances”**: the assessment standard (quantity, value, frequency, etc.).
4. **“Or a fine”**: the conditions for a fine-only penalty.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 340 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AquaticResourceFishingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AquaticResourceFishingCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

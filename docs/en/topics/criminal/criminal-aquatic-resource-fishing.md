# Illegally fishing aquatic products: elements and fixed-term bounds under Criminal Law Art. 340

[中文](../../../topics/criminal/criminal-aquatic-resource-fishing.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AquaticResourceFishingCrime.lean) · [Mapping](../../mapping/criminal/criminal-aquatic-resource-fishing.md)

Article 340 applies to fishing in a closed area, during a closed season or with prohibited gear or methods in violation of aquatic resource protection regulations, where the circumstances are serious. The penalties are fixed-term imprisonment of not more than three years, criminal detention, public surveillance or a fine.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 340; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “aquatic resource protection regulations”, “closed fishing area”, “closed fishing season”, “prohibited tools or methods”, “aquatic products” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention, public surveillance and fines.

## Boundaries proved by the model

- **Article 340 (elements)**: violates aquatic resource protection regulations ∧ (fishes in a closed area ∨ closed season ∨ with prohibited tools or methods) ∧ serious circumstances → elements established.
- **Article 340 fixed-term bounds**: 6–36 months inclusive. The test excludes criminal detention, public surveillance and fines.

## Examples and boundaries

- A violation, at least one listed fishing circumstance and serious circumstances must all be established. Negating the violation, negating seriousness or ruling out all three fishing circumstances negates the result. Other cases remain undetermined. For example, with a violation established and seriousness unresolved, the result is negative if all three fishing circumstances are ruled out and undetermined if one is established.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

The month test takes a known proposed term of imprisonment under Article 340. The Article 45 exceptions for commutation under Article 50 and combined sentences under Article 69 are outside its scope. An unknown term must not be entered as zero. A known term of 5 or 37 months illustrates an out-of-range input.

## Questions for legal review

1. **“Aquatic resource protection regulations”**: scope (statutes, administrative regulations, etc.).
2. **“Closed fishing area”, “closed fishing season”, “prohibited tools or methods”**: the basis of determination and manner of publication.
3. **“Serious circumstances”**: the assessment standard (quantity, value, frequency, etc.).
4. **“Or a fine”**: the conditions for a fine-only penalty.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 340 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AquaticResourceFishingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` is checked in CI.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AquaticResourceFishingCrime.lean --check-downstream` generated 31 candidates. The local run sampled 24 under the default cap. All 24 were valid and killed.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

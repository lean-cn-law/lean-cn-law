# Illegal disposal of imported solid waste, unauthorized import of solid waste and referral to smuggling waste: Criminal Law Art. 339

[中文](../../../topics/criminal/criminal-solid-waste-imports.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SolidWasteImportsCrime.lean) · [Mapping](../../mapping/criminal/criminal-solid-waste-imports.md)

Article 339 of the Criminal Law provides: violating State regulations, bringing solid waste from abroad into the territory for dumping, stacking or disposal — up to five years or criminal detention and fine; causing a major environmental pollution accident causing major losses to public or private property or serious harm to human health: five to ten years and fine; especially serious consequences: ten years or more and fine. Without permission of the competent department under the State Council, importing solid waste as raw material without authorization, causing a major environmental pollution accident causing major losses to public or private property or serious harm to human health — up to five years or criminal detention and fine; especially serious consequences: five to ten years and fine. Under the pretext of raw-material use, importing solid, liquid or gaseous waste that cannot be used as raw material: convicted and punished under Article 152 paras. 2 and 3.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 339; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “violating State regulations”, “solid waste from abroad”, “dumping, stacking or disposal”, “major environmental pollution accident”, “major losses or serious harm”, “especially serious consequences”, “permission of the competent department” and “waste unusable as raw material”; criminal detention and fine; the elements and penalties of Article 152 paras. 2 and 3; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 339 para. 1**: three-way elements; three penalty tiers (basic, accident, especially serious; exclusive); fixed-term bounds 6–60, 60–120, 120–180 months.
- **Article 339 para. 2**: three-way elements; two penalty tiers (basic, especially serious; exclusive); fixed-term bounds 6–60, 60–120 months.
- **Article 339 para. 3**: under pretext of raw-material use ∧ imports waste unusable as raw material → convicted and punished under Article 152 paras. 2 and 3.

## Examples and boundaries

- Month bounds: 5/6/60/61 for 6–60; 59/60/120/121 for 60–120; 119/120/180/181 for 120–180.
- Three-tier and two-tier exclusivity: when elements are established and the circumstances are undetermined, the corresponding tier is undetermined.

## Questions for legal review

1. **“Violating State regulations”**: level and scope.
2. **“Major environmental pollution accident causing major losses or serious harm”**: the assessment standard.
3. **“Especially serious consequences”**: the assessment standard.
4. **“Under the pretext of raw-material use” and linkage with Article 152 paras. 2 and 3**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 339 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SolidWasteImportsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.SolidWasteImportsCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

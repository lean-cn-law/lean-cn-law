# Announcing release from public surveillance upon expiry: the three requirements under Criminal Law Art. 40

[中文](../../../topics/criminal/criminal-public-surveillance-release.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceReleaseCrime.lean) · [Mapping](../../mapping/criminal/criminal-public-surveillance-release.md)

Article 40 of the Criminal Law provides: when the term of public surveillance of an offender expires, the executing authority shall immediately announce the release from public surveillance to the offender and to the masses of the unit where the offender works or the place where the offender resides.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 40.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “offender sentenced to public surveillance”, “term expires”, “executing authority” and “unit or community”; the Article 38 term and Article 39 duties.

## Boundaries proved by the model

- **Article 40 (release announcement)**: offender sentenced to public surveillance ∧ term expires ∧ executing authority announces release to offender and unit/community → Article 40 requirement satisfied.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Executing authority”**: specific organ and duties.
2. **“Masses of the unit or place of residence”**: scope.
3. **“Announcing release from public surveillance”**: form and procedure.
4. **Interaction with Articles 38 and 39**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 40 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceReleaseCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceReleaseCrime.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

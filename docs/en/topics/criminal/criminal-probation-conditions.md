# Conditions for probation: elements, disposition tiers and numeric thresholds under Criminal Law Art. 72

[中文](../../../topics/criminal/criminal-probation-conditions.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ProbationConditionsCrime.lean) · [Mapping](../../mapping/criminal/criminal-probation-conditions.md)

Article 72 of the Criminal Law provides: for offenders sentenced to criminal detention or fixed-term imprisonment of up to three years who simultaneously meet the following conditions, probation may be granted; for offenders among them under eighteen, pregnant women, and persons aged seventy-five or over, probation shall be granted: (1) the circumstances of the crime are relatively minor; (2) the offender shows repentance; (3) there is no risk of reoffending; (4) granting probation will have no major adverse impact on the community where the offender lives.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 72; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “minor circumstances”, “shows repentance”, “no risk of reoffending”, “no major adverse impact on the community” and “pregnant woman”; Article 74 exclusions, Article 73 probation period, para. 2 prohibitions, para. 3 accessory penalties, revocation of probation and sentencing discretion.

## Boundaries proved by the model

- **Article 72 para. 1 (conditions)**: sentenced to detention or up to three years ∧ minor circumstances ∧ shows remorse ∧ no reoffense risk ∧ no major community impact → probation conditions satisfied.
- **Article 72 para. 1 (may/shall tiers)**: conditions satisfied and not among the three categories → probation may be granted; conditions satisfied and under eighteen, pregnant woman or aged seventy-five or over → probation shall be granted; the tiers are exclusive.
- **Article 72 para. 1 “up to three years” range**: fixed-term months must be between 6 and 36 (inclusive); criminal detention is outside the numeric domain of this model.
- **Article 72 para. 1 age thresholds**: under eighteen ↔ age < 18; aged seventy-five or over ↔ age ≥ 75; the two are exclusive.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Exclusivity: when conditions are satisfied and membership in the three categories is undetermined, both tiers are undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.
- Age bounds: 17 counts as “under eighteen”; 18 and 74 count as neither; 75 counts as “aged seventy-five or over”.

## Questions for legal review

1. **“Minor circumstances”, “shows repentance”, “no risk of reoffending”, “no major adverse impact on the community”**: the assessment standard.
2. **“Under eighteen”, “pregnant woman”, “aged seventy-five or over”**: scope.
3. **Numeric treatment of criminal detention as a precondition**: this model numericizes only “up to three years”; criminal detention is outside the numeric domain.
4. **Interaction with Article 74 exclusions and Article 73 probation period**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 72 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationConditionsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationConditionsCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

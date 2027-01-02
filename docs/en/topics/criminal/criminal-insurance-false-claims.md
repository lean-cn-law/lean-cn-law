# Insurance company staff making false claims: elements and offence referral under Criminal Law Art. 183

[中文](../../../topics/criminal/criminal-insurance-false-claims.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/InsuranceFalseClaimsCrime.lean) · [Mapping](../../mapping/criminal/criminal-insurance-false-claims.md)

Article 183 of the Criminal Law provides: insurance company staff who, taking advantage of their position, deliberately fabricate an insurance accident that never occurred to make a false claim and fraudulently obtain insurance money for themselves, are convicted and punished under Article 271. Where staff of State-owned insurance companies, or persons delegated by State-owned insurance companies to perform public duties in non-State-owned insurance companies, commit the act in the preceding paragraph, they are convicted and punished under Articles 382 and 383.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 183.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “insurance company staff”, “taking advantage of position”, “deliberately fabricating an insurance accident to make a false claim”, “obtaining insurance money for self”, “staff of State-owned insurance companies” and “persons delegated to perform public duties in non-State-owned insurance companies”; the quantitative standards and sentencing of Articles 271, 382 and 383.

## Boundaries proved by the model

- **Article 183 para. 1 (elements)**: insurance company staff ∧ takes advantage of position ∧ fabricates an insurance accident for a false claim ∧ obtains insurance money for self → convicted and punished under Article 271.
- **Article 183 para. 2 (elements)**: staff of State-owned insurance companies or persons delegated to perform public duties in non-State-owned insurance companies ∧ commits the act in the preceding paragraph → convicted and punished under Articles 382 and 383.

## Examples and boundaries

- Para. 1: all four elements established → referral established; any element negated → negated; with no element negated, an undetermined element → undetermined.
- Para. 2: both elements established → referral established; any element negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Taking advantage of position”**: the assessment standard.
2. **“Deliberately fabricating an insurance accident to make a false claim”**: forms of conduct.
3. **“Fraudulently obtaining insurance money for self”**: scope.
4. **“Staff of State-owned insurance companies” and “persons delegated to perform public duties in non-State-owned insurance companies”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 183 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InsuranceFalseClaimsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InsuranceFalseClaimsCrime.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

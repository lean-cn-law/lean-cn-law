# False contribution of capital or withdrawal of contributed capital: elements, fixed-term and fine ratio bounds under Criminal Law Art. 159

[中文](../../../topics/criminal/criminal-false-capital-contribution.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FalseCapitalContributionCrime.lean) · [Mapping](../../mapping/criminal/criminal-false-capital-contribution.md)

Article 159 of the Criminal Law provides: company promoters or shareholders who, in violation of the Company Law, fail to deliver money or property or to transfer property rights, falsely contribute capital, or withdraw their contributed capital after the company is established, where the amount is huge, the consequences are serious, or other serious circumstances exist — up to five years or criminal detention, and/or a fine of 2% to 10% of the falsely contributed or withdrawn capital. Where a unit commits the crime in the preceding paragraph, the unit is fined, and the directly responsible persons in charge and other directly responsible personnel are sentenced to up to five years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 159; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “violating the Company Law”, “failing to deliver money or property or to transfer property rights”, “false capital contribution”, “withdrawing contributed capital” and “huge amount, serious consequences or other serious circumstances”; criminal detention; the choice between combined and sole fine; para. 2 unit crime; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 159 para. 1 (elements)**: company promoter or shareholder ∧ false capital contribution or withdrawal ∧ (huge amount, serious consequences or other serious circumstances) → elements established.
- **Article 159 fixed-term bounds**: up to five years = 6–60 months.
- **Article 159 fine ratio bounds**: 100 × fine ≥ 2 × base ∧ 100 × fine ≤ 10 × base (2% to 10%, inclusive, in fen).

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Fixed-term: 5 months negated, 6 and 60 months established, 61 negated.
- Fine ratio: with a base of 100,000 yuan (10,000,000 fen), 199,999 fen (1.99999%) negated, 200,000 fen (2%) established, 1,000,000 fen (10%) established, 1,000,001 fen (10.00001%) negated.

## Questions for legal review

1. **“Violating the Company Law”**: interaction with the current Company Law (2023 revision).
2. **“False capital contribution” and “withdrawing contributed capital”**: forms of conduct.
3. **“Huge amount, serious consequences or other serious circumstances”**: the assessment standard and judicial interpretations.
4. **Para. 2 unit crime**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 159 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseCapitalContributionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FalseCapitalContributionCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

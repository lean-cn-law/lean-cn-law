# Falsely reporting registered capital: elements, fixed-term and fine ratio bounds under Criminal Law Art. 158

[中文](../../../topics/criminal/criminal-false-registered-capital.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FalseRegisteredCapitalCrime.lean) · [Mapping](../../mapping/criminal/criminal-false-registered-capital.md)

Article 158 of the Criminal Law provides: applying for company registration by using false certification documents or other fraudulent means to falsely report registered capital, deceiving the company registration authority to obtain registration, where the falsely reported capital is huge, the consequences are serious, or other serious circumstances exist — up to three years or criminal detention, and/or a fine of 1% to 5% of the falsely reported registered capital. Where a unit commits the crime in the preceding paragraph, the unit is fined, and the directly responsible persons in charge and other directly responsible personnel are sentenced to up to three years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 158; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “false certification documents”, “other fraudulent means”, “company registration authority”, “obtaining registration” and “huge amount, serious consequences or other serious circumstances”; criminal detention; the choice between combined and sole fine; para. 2 unit crime; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 158 para. 1 (elements)**: uses false documents or other fraud to falsely report registered capital ∧ deceives the registration authority and obtains registration ∧ (huge amount, serious consequences or other serious circumstances) → elements established.
- **Article 158 fixed-term bounds**: up to three years = 6–36 months.
- **Article 158 fine ratio bounds**: 100 × fine ≥ falsely reported capital ∧ 100 × fine ≤ 5 × falsely reported capital (1% to 5%, inclusive, in fen).

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Fixed-term: 5 months negated, 6 and 36 months established, 37 negated.
- Fine ratio: with falsely reported capital of 100,000 yuan (10,000,000 fen), 99,999 fen (0.99999%) negated, 100,000 fen (1%) established, 500,000 fen (5%) established, 500,001 fen (5.00001%) negated.

## Questions for legal review

1. **“Other fraudulent means”**: scope.
2. **“Huge amount, serious consequences or other serious circumstances”**: the assessment standard and judicial interpretations.
3. **Para. 2 unit crime**: fine on the unit and treatment of direct personnel (not modeled).
4. **Combined or sole fine**: the selection standard (not modeled).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 158 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseRegisteredCapitalCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FalseRegisteredCapitalCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

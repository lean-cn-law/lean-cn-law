# Bribing non-State functionaries: elements and fixed-term bounds under Criminal Law Art. 164

[中文](../../../topics/criminal/criminal-bribing-company-employees.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/BribingCompanyEmployeesCrime.lean) · [Mapping](../../mapping/criminal/criminal-bribing-company-employees.md)

Article 164 of the Criminal Law provides: for the purpose of seeking improper benefits, giving property to an employee of a company, enterprise or other unit, where the amount is relatively large — up to three years or criminal detention, and a fine; where the amount is huge: three to ten years and a fine. For the purpose of seeking improper commercial benefits, giving property to a foreign public official or an official of an international public organization is punished under the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 164; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “improper benefits”, “improper commercial benefits”, “employee of a company, enterprise or other unit”, “foreign public official or official of an international public organization”, “relatively large amount”, “huge amount” and “voluntary disclosure before prosecution”; fines; para. 3 unit crimes; para. 4 mitigation or exemption; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 164 para. 1 (elements)**: seeks improper benefits ∧ gives property to an employee of a company, enterprise or other unit ∧ amount relatively large → elements established.
- **Article 164 para. 1 (two penalty tiers)**: elements established and amount not huge → basic tier; elements established and amount huge → aggravated tier; the tiers are exclusive.
- **Article 164 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to ten years = 36–120 months.
- **Article 164 para. 2 (elements)**: seeks improper commercial benefits ∧ gives property to a foreign public official or an official of an international public organization → punished under the preceding paragraph.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and huge amount is undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated.

## Questions for legal review

1. **“Improper benefits” and “improper commercial benefits”**: meaning and assessment standard.
2. **“Employee of a company, enterprise or other unit”**: scope.
3. **“Relatively large amount” and “huge amount”**: specific amount thresholds (judicial interpretations).
4. **Para. 4 voluntary disclosure before prosecution**: mitigation or exemption (not modeled).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 164 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BribingCompanyEmployeesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BribingCompanyEmployeesCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

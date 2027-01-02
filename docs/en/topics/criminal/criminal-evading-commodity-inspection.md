# Evading commodity inspection: elements and fixed-term bounds under Criminal Law Art. 230

[中文](../../../topics/criminal/criminal-evading-commodity-inspection.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/EvadingCommodityInspectionCrime.lean) · [Mapping](../../mapping/criminal/criminal-evading-commodity-inspection.md)

Article 230 of the Criminal Law provides: violating the Import and Export Commodity Inspection Law, evading commodity inspection, selling or using imported commodities subject to inspection without inspection, or exporting export commodities subject to inspection without passing inspection, in serious circumstances — up to three years or criminal detention, and/or a fine.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 230; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “violating the Import and Export Commodity Inspection Law”, “evading inspection”, “import/export commodities subject to inspection”, “selling/using or exporting without inspection” and “serious circumstances”; criminal detention and fine; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 230 (elements)**: violates the inspection law ∧ evades inspection ∧ (sells/uses uninspected imports or exports uninspected exports) ∧ serious circumstances → elements established.
- **Article 230 fixed-term bounds**: up to three years = 6–36 months.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Violating the Import and Export Commodity Inspection Law”**: scope of norms.
2. **“Evading commodity inspection”**: forms of conduct.
3. **“Commodities subject to inspection”**: catalogue scope.
4. **“Serious circumstances”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 230 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EvadingCommodityInspectionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EvadingCommodityInspectionCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

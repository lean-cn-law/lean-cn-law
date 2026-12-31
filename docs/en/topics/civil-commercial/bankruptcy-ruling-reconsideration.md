# Application for reconsideration of court rulings: Enterprise Bankruptcy Law Art. 66

[中文](../../../topics/civil-commercial/bankruptcy-ruling-reconsideration.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/RulingReconsideration.lean) · [Mapping](../../mapping/civil-commercial/bankruptcy-ruling-reconsideration.md)

Article 66 of the Enterprise Bankruptcy Law provides: 债权人对人民法院依照本法第六十五条第一款作出的裁定不服的，债权额占无财产担保债权总额二分之一以上的债权人对人民法院依照本法第六十五条第二款作出的裁定不服的，可以自裁定宣布之日或者收到通知之日起十五日内向该人民法院申请复议。复议期间不停止裁定的执行。

## Sources and scope

- The Enterprise Bankruptcy Law of the PRC (`cn_03_020`, adopted 2006-08-27, effective 2007-06-01).
- Distinct from the existing `Bankruptcy` modules; no duplication.
- Not covered: specific assessment of standing, 15-day period and non-suspension of enforcement.

## Boundaries proved by the model

- **Article 66**: qualifying creditor dissatisfied with the relevant Article 65 ruling ∧ 0 < total unsecured claims and 2 × represented claims ≥ total ∧ applicationDays ≤ 15 ∧ reconsideration does not suspend enforcement.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Claims representing at least one half of total unsecured claims”**: single creditor vs aggregation of multiple creditors.
2. **“Within 15 days”**: starting point and extension.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 66 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.RulingReconsideration` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.RulingReconsideration.lean --check-downstream` generated 20 candidates (killed 20/20, left 0 survivors, 2 invalid mutants).
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

# Operation of high-risk sports items: Sports Law Art. 105

[中文](../../../topics/administrative/sports-high-risk-items.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/HighRiskSportsItems.lean) · [Mapping](../../mapping/administrative/sports-high-risk-items.md)

Article 105 of the Sports Law provides: 经营高危险性体育项目，应当符合下列条件，并向县级以上地方人民政府体育行政部门提出申请：（一）相关体育设施符合国家标准；（二）具有达到规定数量的取得相应国家职业资格证书或者职业技能等级证书的社会体育指导人员和救助人员；（三）具有相应的安全保障、应急救援制度和措施。县级以上地方人民政府体育行政部门应当自收到申请之日起三十日内进行实地核查，并作出批准或者不予批准的决定。予以批准的，应当发给许可证；不予批准的，应当书面通知申请人并说明理由。国务院体育行政部门会同有关部门制定、调整高危险性体育项目目录并予以公布。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of conditions, application, 30-day deadline, decisions and catalogue.

## Boundaries proved by the model

- **Article 105**: facilities meet national standards ∧ required number of certified guides and rescuers ∧ safety guarantee and emergency rescue systems and measures ∧ application to sports administrative department ∧ on-site verification and decision within 30 days ∧ license issued or written denial with reasons ∧ high-risk sport item catalogue formulated/adjusted/published.

## Examples and boundaries

- Seven-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Within 30 days”**: starting point and consequences of delay.
2. **“Required number”**: numerical standards and certificate types.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 105 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

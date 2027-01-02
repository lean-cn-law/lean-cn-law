# Responsibilities of all parties: Anti-Telecom Fraud Law Art. 6

[中文](../../../topics/criminal/anti-telecom-fraud-responsibilities.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Responsibilities.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-responsibilities.md)

Article 6 of the Anti-Telecom and Online Fraud Law provides: 国务院建立反电信网络诈骗工作机制，统筹协调打击治理工作。地方各级人民政府组织领导本行政区域内反电信网络诈骗工作，确定反电信网络诈骗目标任务和工作机制，开展综合治理。公安机关牵头负责反电信网络诈骗工作，金融、电信、网信、市场监管等有关部门依照职责履行监管主体责任，负责本行业领域反电信网络诈骗工作。人民法院、人民检察院发挥审判、检察职能作用，依法防范、惩治电信网络诈骗活动。电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者承担风险防控责任，建立反电信网络诈骗内部控制机制和安全责任制度，加强新业务涉诈风险安全评估。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “working mechanism”, “objectives and tasks”, “regulatory responsibility”, “risk prevention responsibility”, “internal control and safety liability systems” and “risk assessment for new businesses”.

## Boundaries proved by the model

- **Article 6 para. 1**: State Council establishes mechanism ∧ coordinates.
- **Article 6 para. 2**: local governments lead ∧ determine objectives/tasks/mechanism ∧ comprehensive governance.
- **Article 6 para. 3**: public security organ leads ∧ departments perform regulatory responsibility ∧ responsible for industry work.
- **Article 6 para. 4**: courts and procuratorates perform functions ∧ prevent and punish according to law.
- **Article 6 para. 5**: relevant operators ∧ risk prevention responsibility ∧ internal control and safety liability systems ∧ new business risk assessment.

## Examples and boundaries

- Each group is a conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Lead responsibility”**: boundary with other departments.
2. **“Regulatory responsibility”**: content.
3. **“New business fraud risk assessment”**: requirements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 6 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Responsibilities` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Responsibilities.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

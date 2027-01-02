# 各方职责与主体责任：反电信网络诈骗法第6条

[English](../../en/topics/criminal/anti-telecom-fraud-responsibilities.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Responsibilities.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-responsibilities.md)

《反电信网络诈骗法》第6条规定：国务院建立反电信网络诈骗工作机制，统筹协调打击治理工作。地方各级人民政府组织领导本行政区域内反电信网络诈骗工作，确定反电信网络诈骗目标任务和工作机制，开展综合治理。公安机关牵头负责反电信网络诈骗工作，金融、电信、网信、市场监管等有关部门依照职责履行监管主体责任，负责本行业领域反电信网络诈骗工作。人民法院、人民检察院发挥审判、检察职能作用，依法防范、惩治电信网络诈骗活动。电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者承担风险防控责任，建立反电信网络诈骗内部控制机制和安全责任制度，加强新业务涉诈风险安全评估。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“工作机制”“目标任务”“监管主体责任”“风险防控责任”“内部控制机制和安全责任制度”“新业务涉诈风险安全评估”的认定。

## 模型核到的边界

- **第6条第一款**：国务院建立工作机制 ∧ 统筹协调。
- **第6条第二款**：地方政府组织领导 ∧ 确定目标任务和工作机制 ∧ 综合治理。
- **第6条第三款**：公安机关牵头 ∧ 有关部门履行监管主体责任 ∧ 负责本行业领域工作。
- **第6条第四款**：法院检察院发挥职能 ∧ 依法防范惩治。
- **第6条第五款**：四类经营者 ∧ 承担风险防控责任 ∧ 建立内部控制与安全责任制度 ∧ 加强新业务风险安全评估。

## 算例与边界

- 各款为合取结构：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“牵头负责”**：与有关部门职责边界。
2. **“监管主体责任”**：内容。
3. **“新业务涉诈风险安全评估”**：要求。

## 范围与验证

- 模型证明的是第6条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Responsibilities`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Responsibilities.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

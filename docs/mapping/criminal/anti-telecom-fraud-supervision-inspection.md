## 《反电信网络诈骗法》第二十八条：部门监督检查与依法规范开展

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：金融、电信、网信部门依照职责对银行业金融机构、非银行支付机构、电信业务经营者、互联网服务提供者落实本法规定情况进行监督检查。有关监督检查活动应当依法规范开展。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.SupervisionInspection`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.SupervisionInspection`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条第一句（监督检查） | 金融、电信、网信部门 ∧ 依照职责对相关机构、经营者落实本法规定情况进行监督检查 → 第28条第一句要求成立。 | `art28_supervision_inspection_iff`, `art28_supervision_inspection_negated_iff`, `art28_supervision_inspection_edges` |
| 第28条第二句（依法规范开展） | 有关监督检查活动 ∧ 依法规范开展 → 第28条第二句要求成立。 | `art28_lawful_and_standardized_inspection_iff`, `art28_lawful_and_standardized_inspection_negated_iff`, `art28_lawful_and_standardized_inspection_edges` |

**未纳入本模块。** “金融、电信、网信部门”“依照职责”“落实本法规定情况”“依法规范开展”的认定，均由外部规范或事实核定。

**适用说明。** 第28条两句均为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.SupervisionInspection`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.SupervisionInspection.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-supervision-inspection.json`](../../../data/semantic_coverage/anti-telecom-fraud-supervision-inspection.json)。

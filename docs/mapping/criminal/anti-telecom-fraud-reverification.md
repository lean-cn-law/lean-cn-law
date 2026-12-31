## 《反电信网络诈骗法》第十一条：涉诈异常电话卡用户重新实名核验与功能限制

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：电信业务经营者对监测识别的涉诈异常电话卡用户应当重新进行实名核验，根据风险等级采取有区别的、相应的核验措施。对未按规定核验或者核验未通过的，电信业务经营者可以限制、暂停有关电话卡功能。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.Reverification`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.Reverification`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第11条第一句（重新核验） | 电信业务经营者 ∧ 涉诈异常电话卡用户 ∧ 重新实名核验 ∧ 根据风险等级采取有区别的、相应的核验措施 → 第11条第一句要求成立。 | `art11_real_name_reverification_iff`, `art11_real_name_reverification_negated_iff`, `art11_real_name_reverification_edges` |
| 第11条第二句（功能限制） | 未按规定核验或者核验未通过 ∧ 限制、暂停有关电话卡功能 → 第11条第二句权限成立。 | `art11_restrict_or_suspend_iff`, `art11_restrict_or_suspend_negated_iff`, `art11_restrict_or_suspend_edges` |

**未纳入本模块。** “涉诈异常电话卡用户”“风险等级”“有区别的、相应的核验措施”“核验未通过”的认定，均由外部规范或事实核定。

**适用说明。** 第11条第一句为四要件合取，第二句为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Reverification`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Reverification.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第011条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-reverification.json`](../../../data/semantic_coverage/anti-telecom-fraud-reverification.json)。

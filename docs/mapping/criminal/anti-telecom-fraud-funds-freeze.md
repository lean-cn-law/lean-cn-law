## 《反电信网络诈骗法》第二十条：涉案资金查询止付冻结解冻返还制度与配合义务

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：国务院公安部门会同有关部门建立完善电信网络诈骗涉案资金即时查询、紧急止付、快速冻结、及时解冻和资金返还制度，明确有关条件、程序和救济措施。公安机关依法决定采取上述措施的，银行业金融机构、非银行支付机构应当予以配合。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.FundsFreeze`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.FundsFreeze`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第20条第一款（资金措施制度） | 国务院公安部门会同有关部门 ∧ 建立完善涉案资金即时查询、紧急止付、快速冻结、及时解冻和资金返还制度 ∧ 明确条件程序和救济措施 → 第20条第一款要求成立。 | `art20_funds_measures_system_iff`, `art20_funds_measures_system_negated_iff`, `art20_funds_measures_system_edges` |
| 第20条第二款（配合义务） | 公安机关依法决定采取上述措施 ∧ 银行业金融机构、非银行支付机构予以配合 → 第20条第二款要求成立。 | `art20_cooperation_iff`, `art20_cooperation_negated_iff`, `art20_cooperation_edges` |

**未纳入本模块。** “即时查询、紧急止付、快速冻结、及时解冻和资金返还制度”“有关条件、程序和救济措施”“依法决定”的认定，均由外部规范或事实核定。

**适用说明。** 第20条第一款为三要件合取，第二款为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.FundsFreeze`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.FundsFreeze.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第020条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-funds-freeze.json`](../../../data/semantic_coverage/anti-telecom-fraud-funds-freeze.json)。

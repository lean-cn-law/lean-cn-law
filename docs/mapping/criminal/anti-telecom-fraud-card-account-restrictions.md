## 《反电信网络诈骗法》第三十一条：禁止非法买卖出租出借卡账户账号、信用记录限制措施与申诉救济

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：任何单位和个人不得非法买卖、出租、出借电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等，不得提供实名核验帮助；不得假冒他人身份或者虚构代理关系开立上述卡、账户、账号等。对经设区的市级以上公安机关认定的实施前款行为的单位、个人和相关组织者，以及因从事电信网络诈骗活动或者关联犯罪受过刑事处罚的人员，可以按照国家有关规定记入信用记录，采取限制其有关卡、账户、账号等功能和停止非柜面业务、暂停新业务、限制入网等措施。对上述认定和措施有异议的，可以提出申诉，有关部门应当建立健全申诉渠道、信用修复和救济制度。具体办法由国务院公安部门会同有关主管部门规定。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.CardAccountRestrictions`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.CardAccountRestrictions`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第31条第一款（禁止行为） | 任何单位和个人 ∧ （非法买卖出租出借卡账户账号等 ∨ 实名核验帮助 ∨ 假冒身份或虚构代理关系开立） → 第31条第一款禁止要求成立。 | `art31_prohibited_card_account_acts_iff`, `art31_prohibited_card_account_acts_negated_iff`, `art31_prohibited_card_account_acts_edges` |
| 第31条第二款第一句（信用记录与限制措施） | 经设区的市级以上公安机关认定 ∧ 实施前款行为或者因诈骗关联犯罪受过刑事处罚 ∧ 记入信用记录并采取限制措施 → 第31条第二款第一句要求成立。 | `art31_credit_record_and_measures_iff`, `art31_credit_record_and_measures_negated_iff`, `art31_credit_record_and_measures_edges` |
| 第31条第二款第二句（异议申诉与救济） | 对认定措施有异议 ∧ 提出申诉 ∧ 建立健全申诉渠道、信用修复和救济制度 → 第31条第二款第二句要求成立。 | `art31_appeal_and_remedies_iff`, `art31_appeal_and_remedies_negated_iff`, `art31_appeal_and_remedies_edges` |

**未纳入本模块。** “电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等”“实名核验帮助”“假冒他人身份或者虚构代理关系”“设区的市级以上公安机关”“信用记录”“申诉渠道、信用修复和救济制度”的认定，均由外部规范或事实核定。

**适用说明。** 第31条第一款为择一禁止（三行为任一），第二款两句均为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.CardAccountRestrictions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.CardAccountRestrictions.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第031条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-card-account-restrictions.json`](../../../data/semantic_coverage/anti-telecom-fraud-card-account-restrictions.json)。

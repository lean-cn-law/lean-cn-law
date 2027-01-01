## 《反电信网络诈骗法》第三十一条：禁止非法买卖出租出借卡账户账号、信用记录限制措施与申诉救济

[《中华人民共和国反电信网络诈骗法》第31条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4d2f14016988480e979f4cd49251e07a.html)（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.CardAccountRestrictions` · 命名空间 `CnLaw.Semantics.AntiTelecomFraud.CardAccountRestrictions`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第一款 | 三类禁止行为之一。 | `art31_prohibited_card_account_acts_iff`, `art31_prohibited_card_account_acts_negated_iff`, `art31_prohibited_card_account_acts_edges` |
| 第二款第一类 | 前款行为人或相关组织者，且获相应公安认定。 | `art31_recognized_subject_iff`, `art31_recognized_subject_negated_iff`, `art31_recognized_subject_edges` |
| 第二款对象 | 第一类或受过相应刑事处罚的人员。 | `art31_subject_scope_iff`, `art31_subject_scope_negated_iff`, `art31_subject_scope_edges`, `art31_penalty_sufficient_for_scope` |
| 程序记录 | 呈报且已获审核认定。 | `art31_report_and_approval_iff`, `art31_report_and_approval_negated_iff`, `art31_report_and_approval_edges` |
| 实施记录 | 信用记录或限制等措施中至少一类已实施。 | `art31_measures_observed_iff`, `art31_measures_observed_negated_iff`, `art31_measures_observed_edges`, `art31_distinct_grounds_pending_review` |
| 申诉资格 | 对认定或措施有异议即可，渠道和实际申诉均非前提。 | `art31_appeal_right_iff`, `art31_appeal_right_negated_iff`, `art31_appeal_right_edges`, `art31_appeal_independent` |
| 制度履行 | 申诉渠道、信用修复和救济制度均已落实。 | `art31_remedy_system_iff`, `art31_remedy_system_negated_iff`, `art31_remedy_system_edges` |

第一款判断单位、个人是否实施非法交易、出租出借相关卡或账户等行为，提供实名核验帮助，或假冒身份、虚构代理关系开立有关卡、账户、账号等。第二款有两类对象事由。第一类要求实施第一款行为或为相关组织者，且经设区的市级以上公安机关相应认定。第二类是因电信网络诈骗活动或者关联犯罪受过刑事处罚的人员。保留两种事由各自的值，任一类成立就进入本款可依国家有关规定采取措施的对象范围。

另记是否呈报、是否获审核认定、实施前书面告知、记入信用记录和采取限制等措施。程序查询只核对呈报且获审核认定。措施查询只核对至少有一类已实施。进入对象范围不能省略审核。程序和措施是否全部合法仍需另查。

对上述认定或措施有异议即可提出申诉。模型将两者理解为并列的异议对象。是否已申诉单独记录。部门须建立健全申诉渠道、信用修复和救济制度，履行情况不改变个人的申诉资格。

[《电信网络诈骗及其关联违法犯罪联合惩戒办法》](https://www.miit.gov.cn/zcfg/qtl/art/2025/art_a448c137a4e3435f89362ba62c71346e.html)自 2024 年 12 月 1 日施行。第9、11、13、14条用作下列情形的对照。未推导办法规定的对象门槛、分级、期限、完整报送与通知程序、到期未解除的申诉路径和解除程序。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第031条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-card-account-restrictions.json`](../../../data/semantic_coverage/anti-telecom-fraud-card-account-restrictions.json)。

## 《反电信网络诈骗法》第十八条：异常账户和可疑交易监测、跨机构统一监测系统与信息使用限制

[《中华人民共和国反电信网络诈骗法》第18条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4d2f14016988480e979f4cd49251e07a.html)（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.BankMonitoring` · 命名空间 `CnLaw.Semantics.AntiTelecomFraud.BankMonitoring`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第一款履行 | 所列机构加强监测并建立完善监测机制。 | `art18_monitoring_system_iff`, `art18_monitoring_system_negated_iff`, `art18_monitoring_system_edges` |
| 第二款履行 | 人民银行统筹建立统一监测系统并会同国务院公安部门完善报告制度。 | `art18_unified_system_iff`, `art18_unified_system_negated_iff`, `art18_unified_system_edges` |
| 第三款履行 | 所列机构监测识别风险并采取必要防范措施。 | `art18_preventive_measures_iff`, `art18_preventive_measures_negated_iff`, `art18_preventive_measures_edges` |
| 第四款收集许可 | 机构、第一款监测和信息必要性均符合要求。 | `art18_collection_permission_iff`, `art18_collection_permission_negated_iff`, `art18_collection_permission_edges` |
| 超出本款许可的收集 | 已收集且本款许可被排除。 | `art18_collection_beyond_permission_iff`, `art18_collection_beyond_permission_negated_iff`, `art18_collection_beyond_permission_edges` |
| 特定用途禁止 | 上述信息用于其他目的且客户未授权。 | `art18_use_prohibition_iff`, `art18_use_prohibition_negated_iff`, `art18_use_prohibition_edges` |
| 违反用途限制 | 禁止成立且确有该项使用。 | `art18_use_violation_iff`, `art18_use_violation_negated_iff`, `art18_use_violation_edges` |
| 边界 | 未收集也未使用时两项不利判断均排除。已授权只排除此项禁止。 | `art18_no_collection_or_use`, `art18_authorized_excludes_this_prohibition` |

前三款分别核对监测机制、跨机构系统和报告制度、按风险采取必要措施等履行事实。结果为否定时，须先区分主体或触发事实不符与措施尚未落实。

第四款前句给出有条件的许可。银行业金融机构、非银行支付机构依第一款开展监测时可以收集必要的交易信息、设备位置信息。判断许可无需输入是否实际收集。实际收集且许可条件被排除，才认定超出本款许可范围。该结果只涉及本款。

后句依信息来源、具体用途和客户对这一用途的授权分别判断。信息属于本款所说的“上述信息”，且用途超出反电信网络诈骗目的、客户明确未授权时，该项使用受禁止。再查实际是否有这种使用，才能判断是否违反。许可、信息来源及实际使用各有自己的核验条件。授权及信息必要性等事实均须另行查明。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第018条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-bank-monitoring.json`](../../../data/semantic_coverage/anti-telecom-fraud-bank-monitoring.json)。

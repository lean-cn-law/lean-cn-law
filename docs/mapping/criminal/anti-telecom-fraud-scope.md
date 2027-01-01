## 《反电信网络诈骗法》第三条：地域与主体适用范围

[《中华人民共和国反电信网络诈骗法》第三条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4d2f14016988480e979f4cd49251e07a.html)（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope` · 命名空间 `CnLaw.Semantics.AntiTelecomFraud.Scope`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第一款 | 境内实施，或中国公民在境外实施。否定只排除本款。 | `art3_scope_iff`, `art3_scope_negated_iff`, `art3_scope_edges` |
| 第二款 | 境外主体针对境内实施或提供帮助。 | `art3_outside_party_iff`, `art3_outside_party_negated_iff`, `art3_outside_party_edges` |
| 第三条整体 | 两款取三值并集。第一款排除时，整体结果等于第二款的结果。 | `art3_overall_scope_iff`, `art3_overall_scope_negated_iff`, `art3_after_first_excluded`, `art3_overall_scope_edges` |

第一款核对两种活动。其一是在境内实施电信网络诈骗，其二是中华人民共和国公民在境外实施电信网络诈骗。第二款核对境外的组织、个人是否针对境内实施电信网络诈骗，或者为他人针对境内实施诈骗提供产品、服务等帮助。

国籍、活动实施地和主体所在地须分别查明。`isPrcCitizen` 是第一款的身份事实，`organizationOrIndividualOutsidePrc` 是第二款的地域事实。两款针对同一事件，任一款成立就存在本条适用路径。两款均排除才排除整条。两款均未确定成立而仍有待核项时，整条待核。

合并查询只回答本条是否提供适用路径。第二款要求依照本法有关规定处理和追究责任。具体处罚、犯罪构成和实际追责情况仍须另行判断。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-scope.json`](../../../data/semantic_coverage/anti-telecom-fraud-scope.json)。

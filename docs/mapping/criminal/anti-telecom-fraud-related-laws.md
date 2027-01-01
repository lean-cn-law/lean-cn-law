## 《反电信网络诈骗法》第四十九条：相关法律的适用

[《中华人民共和国反电信网络诈骗法》第49条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4d2f14016988480e979f4cd49251e07a.html)（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.RelatedLaws` · 命名空间 `CnLaw.Semantics.AntiTelecomFraud.RelatedLaws`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第49条转致条件 | 反诈管理或责任事项，且本法没有规定。 | `art49_related_laws_iff`, `art49_related_laws_negated_iff`, `art49_related_laws_edges` |
| 候选条文 | 满足转致条件且该条文和事项、时间及相关性相符。未选目标不影响转致。 | `art49_candidate_iff`, `art49_candidate_negated_iff`, `art49_gap_without_target`, `art49_no_gap`, `art49_candidate_edges`, `art49_record_edges` |

在《反电信网络诈骗法》适用的前提下，先判断事项是否涉及反诈工作中的有关管理和责任制度，再查本法对此是否没有规定。两项均成立就应启动补充适用。即使还没有选定候选条文，这个要求也已经成立。本法已有规定时，仅排除第四十九条的补充路径。

每次为同一事项和查询日核对一条候选。网络安全法、个人信息保护法、反洗钱法等可分别查询。模型保留法名标识、版别键、条号和外部提供的条文期间，按起日含当日、止日不含当日核对。无止日表示输入记录未列终止日。没有候选、字段缺失、日期无效或期间不成立时，候选核对待定。事项不符或日期在有效期间外则排除该候选。事项、日期匹配后，还须核实相关性。最终结果还要求转致条件成立，任一确定否定均可排除。

事项、缺口、版别真实性、条文存在及效力期间均需外部核实。查询日应处在本法适用范围内。这里不登记其他法律的版本体系，不代替对个案事实、过渡规则及目标法实体条件的判断。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第049条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-related-laws.json`](../../../data/semantic_coverage/anti-telecom-fraud-related-laws.json)。

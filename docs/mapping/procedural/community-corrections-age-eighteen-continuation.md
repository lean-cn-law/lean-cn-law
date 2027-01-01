## 《社区矫正法》第五十八条：在矫正期间年满十八周岁继续按未成年人规定执行

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：未成年社区矫正对象在社区矫正期间年满十八周岁的，继续按照未成年人社区矫正有关规定执行。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.AgeEighteenContinuation` · 命名空间 `CnLaw.Semantics.CommunityCorrections.AgeEighteenContinuation`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第58条继续适用义务 | 未成年社区矫正对象在矫正期间满十八周岁，义务即发生。 | `art58_continuation_iff`, `art58_continuation_negated_iff`, `art58_continuation_edges` |
| 第58条履行与违反 | 义务成立后，分别判断继续适用和未继续适用。 | `art58_performance_iff`, `art58_performance_negated_iff`, `art58_performance_edges` |
| 辅助年龄比较 | 输入整数周岁，检验是否至少为 18。该比较不单独登记。 | `art58_eighteen_age_threshold_iff`, `art58_eighteen_age_threshold_edges` |

判断第五十八条是否适用，要同时确认当事人是未成年社区矫正对象，并且在本次矫正期间满十八周岁。两项均成立就应继续适用未成年人社区矫正有关规定。任一项被否定，本条不触发这项义务。其余情况待核。出生日期、期间起止及具体执行情况由外部核实。

履行和违反分开判断。义务已发生且实际继续适用，才能确认履行。义务已发生且确认没有继续适用，才能确认违反。义务被排除时，两项均不成立。只知道当前年龄不足以还原满十八周岁的时间。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第058条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-age-eighteen-continuation.json`](../../../data/semantic_coverage/community-corrections-age-eighteen-continuation.json)。

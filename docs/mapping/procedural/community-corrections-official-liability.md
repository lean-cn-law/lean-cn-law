## 《社区矫正法》第六十一条：工作人员和其他国家工作人员违法行为与处分、刑事责任

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构工作人员和其他国家工作人员有下列行为之一的，应当给予处分；构成犯罪的，依法追究刑事责任：（一）利用职务或者工作便利索取、收受贿赂的；（二）不履行法定职责的；（三）体罚、虐待社区矫正对象，或者违反法律规定限制或者变相限制社区矫正对象的人身自由的；（四）泄露社区矫正工作秘密或者其他依法应当保密的信息的；（五）对依法申诉、控告或者检举的社区矫正对象进行打击报复的；（六）有其他违纪违法行为的。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.OfficialLiability` · 命名空间 `CnLaw.Semantics.CommunityCorrections.OfficialLiability`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第61条第一至六项 | 任一项成立即可，六项均否定才排除。 | `art61_listed_acts_iff`, `art61_listed_acts_negated_iff`, `art61_listed_acts_edges` |
| 处分 | 身份与行为均成立。 | `art61_disciplinary_liability_iff`, `art61_disciplinary_liability_negated_iff`, `art61_disciplinary_liability_edges` |
| 刑事追责 | 同一身份和行为成立，且构成犯罪。 | `art61_criminal_liability_iff`, `art61_criminal_liability_negated_iff`, `art61_criminal_liability_edges` |
| 共用行为事实 | 行为条件被排除或待核时，两项责任均不能肯定。刑事追责条件成立时，处分条件也成立。 | `art61_no_listed_act`, `art61_listed_act_undetermined`, `art61_criminal_implies_discipline` |
| 履行情况 | 分别核对是否应处分且已处分、应追责且已依法追责。 | `art61_performance_iff`, `art61_performance_negated_iff`, `art61_performance_edges` |

同一名工作人员的同一事件只登记一次六项行为。任一项成立即符合行为条件，六项均否定才排除。没有一项成立且至少一项待核时，行为条件待核。工作人员身份、各项行为以及是否构成犯罪均须另行查明。

社区矫正机构工作人员或其他国家工作人员实施其中一项就应受处分。该行为构成犯罪时，还应依法追究刑事责任。两项责任直接读取同一份行为记录，均不以已经处理为前提。履行模型依次核对处分和刑事追责是否适用且已落实。分量被否定可能源于路径不适用，也可能源于措施未落实。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第061条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-official-liability.json`](../../../data/semantic_coverage/community-corrections-official-liability.json)。

## 《社区矫正法》第六十一条：工作人员和其他国家工作人员违法行为与处分、刑事责任

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构工作人员和其他国家工作人员有下列行为之一的，应当给予处分；构成犯罪的，依法追究刑事责任：（一）利用职务或者工作便利索取、收受贿赂的；（二）不履行法定职责的；（三）体罚、虐待社区矫正对象，或者违反法律规定限制或者变相限制社区矫正对象的人身自由的；（四）泄露社区矫正工作秘密或者其他依法应当保密的信息的；（五）对依法申诉、控告或者检举的社区矫正对象进行打击报复的；（六）有其他违纪违法行为的。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.OfficialLiability`，命名空间 `CnLaw.Semantics.CommunityCorrections.OfficialLiability`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第61条（处分） | 社区矫正机构工作人员和其他国家工作人员 ∧ 有列举行为之一 ∧ 给予处分 → 第61条处分要求成立。 | `art61_disciplinary_liability_iff`, `art61_disciplinary_liability_negated_iff`, `art61_disciplinary_liability_edges` |
| 第61条（刑事责任） | 社区矫正机构工作人员和其他国家工作人员 ∧ 有列举行为之一 ∧ 构成犯罪 ∧ 依法追究刑事责任 → 第61条刑事责任要求成立。 | `art61_criminal_liability_iff`, `art61_criminal_liability_negated_iff`, `art61_criminal_liability_edges` |
| 第61条（列举行为（一）至（六）） | 行为（一）至（六）任一成立 → “有下列行为之一”成立。 | `art61_listed_acts_iff`, `art61_listed_acts_negated_iff`, `art61_listed_acts_edges` |

**未纳入本模块。** “索取、收受贿赂”“不履行法定职责”“体罚、虐待”“违反法律规定限制或者变相限制人身自由”“泄露秘密”“打击报复”“其他违纪违法行为”的认定，均由外部规范或事实核定。

**适用说明。** 第61条处分、刑事责任为合取结构，列举行为（一）至（六）为择一。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.OfficialLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.OfficialLiability.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第061条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-official-liability.json`](../../../data/semantic_coverage/community-corrections-official-liability.json)。

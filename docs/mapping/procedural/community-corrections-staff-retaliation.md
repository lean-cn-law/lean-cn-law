## 《社区矫正法》第六十条：对社区矫正工作人员及其近亲属的侵害行为

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正对象殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关依法给予治安管理处罚。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.StaffRetaliation`，命名空间 `CnLaw.Semantics.CommunityCorrections.StaffRetaliation`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第60条第一句（刑事责任） | 实施殴打、威胁、侮辱、骚扰、报复行为 ∧ 构成犯罪 ∧ 依法追究刑事责任 → 第60条第一句要求成立。 | `art60_criminal_liability_iff`, `art60_criminal_liability_negated_iff`, `art60_criminal_liability_edges` |
| 第60条第二句（治安处罚） | 实施上述行为 ∧ 尚不构成犯罪 ∧ 由公安机关依法给予治安管理处罚 → 第60条第二句要求成立。 | `art60_public_security_penalty_iff`, `art60_public_security_penalty_negated_iff`, `art60_public_security_penalty_edges` |

**未纳入本模块。** “殴打、威胁、侮辱、骚扰、报复”“工作人员和其他依法参与社区矫正工作的人员及其近亲属”“构成犯罪”“尚不构成犯罪”“治安管理处罚”的认定，均由外部规范或事实核定。

**适用说明。** 第60条两句均为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StaffRetaliation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StaffRetaliation.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第060条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-staff-retaliation.json`](../../../data/semantic_coverage/community-corrections-staff-retaliation.json)。

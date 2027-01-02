## 《社区矫正法》第十二条：居民委员会、村民委员会及有关主体的协助义务

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：居民委员会、村民委员会依法协助社区矫正机构做好社区矫正工作。社区矫正对象的监护人、家庭成员，所在单位或者就读学校应当协助社区矫正机构做好社区矫正工作。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.LocalAssistance`，命名空间 `CnLaw.Semantics.CommunityCorrections.LocalAssistance`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第12条第一款（居民委员会、村民委员会协助） | 居民委员会、村民委员会 ∧ 依法协助社区矫正机构 ∧ 做好社区矫正工作 → 第12条第一款要求成立。 | `art12_residents_assistance_iff`, `art12_residents_assistance_negated_iff`, `art12_residents_assistance_edges` |
| 第12条第二款（监护人、家庭成员、单位或学校协助） | 社区矫正对象的监护人、家庭成员，所在单位或者就读学校 ∧ 协助社区矫正机构 ∧ 做好社区矫正工作 → 第12条第二款要求成立。 | `art12_related_parties_assistance_iff`, `art12_related_parties_assistance_negated_iff`, `art12_related_parties_assistance_edges` |

**未纳入本模块。** “居民委员会、村民委员会”“依法协助”“监护人、家庭成员，所在单位或者就读学校”“协助”“做好社区矫正工作”的认定，均由外部规范或事实核定。

**适用说明。** 第12条两款均为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LocalAssistance`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LocalAssistance.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第012条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-local-assistance.json`](../../../data/semantic_coverage/community-corrections-local-assistance.json)。

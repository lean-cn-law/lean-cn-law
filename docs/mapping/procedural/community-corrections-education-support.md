## 《社区矫正法》第三十五条：教育帮扶的场所条件与人民团体协助

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：县级以上地方人民政府及其有关部门应当通过多种形式为教育帮扶社区矫正对象提供必要的场所和条件，组织动员社会力量参与教育帮扶工作。有关人民团体应当依法协助社区矫正机构做好教育帮扶工作。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.EducationSupport`，命名空间 `CnLaw.Semantics.CommunityCorrections.EducationSupport`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第35条第一款（政府支持） | 县级以上地方人民政府及其有关部门 ∧ 通过多种形式提供必要的场所和条件 ∧ 组织动员社会力量参与教育帮扶工作 → 第35条第一款要求成立。 | `art35_government_support_iff`, `art35_government_support_negated_iff`, `art35_government_support_edges` |
| 第35条第二款（人民团体协助） | 有关人民团体 ∧ 依法协助社区矫正机构 ∧ 做好教育帮扶工作 → 第35条第二款要求成立。 | `art35_people_organizations_assistance_iff`, `art35_people_organizations_assistance_negated_iff`, `art35_people_organizations_assistance_edges` |

**未纳入本模块。** “县级以上地方人民政府及其有关部门”“多种形式”“必要的场所和条件”“社会力量”“有关人民团体”的认定，均由外部规范或事实核定。

**适用说明。** 第35条两款均为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EducationSupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EducationSupport.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第035条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-education-support.json`](../../../data/semantic_coverage/community-corrections-education-support.json)。

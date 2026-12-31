## 《社区矫正法》第九条：社区矫正机构的设置、审批与司法所委托

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：县级以上地方人民政府根据需要设置社区矫正机构，负责社区矫正工作的具体实施。社区矫正机构的设置和撤销，由县级以上地方人民政府司法行政部门提出意见，按照规定的权限和程序审批。司法所根据社区矫正机构的委托，承担社区矫正相关工作。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.InstitutionSetup`，命名空间 `CnLaw.Semantics.CommunityCorrections.InstitutionSetup`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第9条第一款第一句（设置机构与实施） | 县级以上地方人民政府根据需要 ∧ 设置社区矫正机构 ∧ 负责社区矫正工作的具体实施 → 要求成立。 | `art9_institution_setup_iff`, `art9_institution_setup_negated_iff`, `art9_institution_setup_edges` |
| 第9条第一款第二句（意见与审批） | 县级以上地方人民政府司法行政部门就设置和撤销提出意见 ∧ 按照规定的权限和程序审批 → 要求成立。 | `art9_institution_approval_iff`, `art9_institution_approval_negated_iff`, `art9_institution_approval_edges` |
| 第9条第二款（司法所委托） | 司法所 ∧ 根据社区矫正机构的委托 ∧ 承担社区矫正相关工作 → 要求成立。 | `art9_judicial_office_entrustment_iff`, `art9_judicial_office_entrustment_negated_iff`, `art9_judicial_office_entrustment_edges` |

**未纳入本模块。** “县级以上地方人民政府”“根据需要”“社区矫正机构”“规定的权限和程序”“司法所”“委托”的认定，均由外部规范或事实核定。

**适用说明。** 第9条三组规则均为合取结构。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InstitutionSetup`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InstitutionSetup.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第009条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-institution-setup.json`](../../../data/semantic_coverage/community-corrections-institution-setup.json)。

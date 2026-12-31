## 《社区矫正法》第十五条：参与社区矫正工作的人员受法律保护

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构工作人员和其他参与社区矫正工作的人员依法开展社区矫正工作，受法律保护。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.LegalProtection`，命名空间 `CnLaw.Semantics.CommunityCorrections.LegalProtection`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第15条（受保护主体范围） | 社区矫正机构工作人员 ∨ 其他参与社区矫正工作的人员 → 属于受法律保护的人员范围。 | `art15_protected_persons_iff`, `art15_protected_persons_negated_iff`, `art15_protected_persons_edges` |
| 第15条（受法律保护） | 属于该人员范围 ∧ 依法开展社区矫正工作 → 受法律保护成立。 | `art15_legal_protection_iff`, `art15_legal_protection_negated_iff`, `art15_legal_protection_edges` |

**未纳入本模块。** “社区矫正机构工作人员”“其他参与社区矫正工作的人员”“依法开展社区矫正工作”“受法律保护”的具体内容，均由外部规范或事实核定。

**适用说明。** 第15条主体范围为择一，保护条件为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LegalProtection`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LegalProtection.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第015条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-legal-protection.json`](../../../data/semantic_coverage/community-corrections-legal-protection.json)。

## 《社区矫正法》第五条：信息化建设与信息共享

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：国家支持社区矫正机构提高信息化水平，运用现代信息技术开展监督管理和教育帮扶。社区矫正工作相关部门之间依法进行信息共享。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.InformationSharing`，命名空间 `CnLaw.Semantics.CommunityCorrections.InformationSharing`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第5条第一句（信息化建设） | 国家支持 ∧ 提高信息化水平 ∧ 运用现代信息技术开展监督管理和教育帮扶 → 第5条第一句要求成立。 | `art5_informatization_iff`, `art5_informatization_negated_iff`, `art5_informatization_edges` |
| 第5条第二句（信息共享） | 社区矫正工作相关部门之间 ∧ 依法进行信息共享 → 第5条第二句要求成立。 | `art5_information_sharing_iff`, `art5_information_sharing_negated_iff`, `art5_information_sharing_edges` |

**未纳入本模块。** “国家支持”“信息化水平”“现代信息技术”“社区矫正工作相关部门”“依法进行信息共享”的认定，均由外部规范或事实核定。

**适用说明。** 第5条第一句为三要件合取，第二句为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InformationSharing`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InformationSharing.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第005条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-information-sharing.json`](../../../data/semantic_coverage/community-corrections-information-sharing.json)。

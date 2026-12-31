## 《社区矫正法》第五十四条：未成年人身份信息与档案信息的保密

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构工作人员和其他依法参与社区矫正工作的人员对履行职责过程中获得的未成年人身份信息应当予以保密。除司法机关办案需要或者有关单位根据国家规定查询外，未成年社区矫正对象的档案信息不得提供给任何单位或者个人。依法进行查询的单位，应当对获得的信息予以保密。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.MinorConfidentiality`，命名空间 `CnLaw.Semantics.CommunityCorrections.MinorConfidentiality`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第54条第一款（身份信息保密） | 工作人员或其他依法参与人员 ∧ 履行职责中获得未成年人身份信息 ∧ 予以保密 → 第54条第一款要求成立。 | `art54_identity_confidentiality_iff`, `art54_identity_confidentiality_negated_iff`, `art54_identity_confidentiality_edges` |
| 第54条第二款第一句（档案信息例外） | 未成年社区矫正对象的档案信息 ∧ 司法机关办案需要或者有关单位根据国家规定查询 → 第54条第二款例外条件成立。 | `art54_archive_exception_iff`, `art54_archive_exception_negated_iff`, `art54_archive_exception_edges` |
| 第54条第二款第一句（禁止提供） | 未成年社区矫正对象的档案信息 ∧ 不具有例外情形 → 第54条第二款禁止提供情形成立。 | `art54_archive_prohibition_iff`, `art54_archive_prohibition_negated_iff`, `art54_archive_prohibition_edges` |
| 第54条第二款第二句（查询单位保密） | 依法进行查询的单位 ∧ 对获得的信息予以保密 → 第54条第二款第二句要求成立。 | `art54_querying_unit_confidentiality_iff`, `art54_querying_unit_confidentiality_negated_iff`, `art54_querying_unit_confidentiality_edges` |

**未纳入本模块。** “未成年人身份信息”“履行职责过程中获得”“司法机关办案需要”“有关单位根据国家规定查询”“档案信息”“依法进行查询的单位”的认定，均由外部规范或事实核定。

**适用说明。** 第54条四组规则均为合取结构。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorConfidentiality`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorConfidentiality.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第054条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-minor-confidentiality.json`](../../../data/semantic_coverage/community-corrections-minor-confidentiality.json)。

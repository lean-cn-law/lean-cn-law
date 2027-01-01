## 《反家庭暴力法》第一至六条：总则（章批次）

[《中华人民共和国反家庭暴力法》](https://xxgk.jcgov.gov.cn/szfgzbm/jcsgaj/fdzdgknr_31177/fgwj_31187/202203/t20220321_1570738.shtml)（`cn_06_023`）于 2015-12-27 通过，依第38条自 2016-03-01 施行。本批按第一章总则合批覆盖第 1 至 6 条（第3条三款、第4条三款、第5条三款、第6条四款），共 15 个模型。

模块 `CnLaw.Semantics.Social.DomesticViolence.GeneralProvisions`，命名空间同。与既有 `DomesticViolence.Handling`、`DomesticViolence.Liability`、`FamilyViolence.Protection`、`ProtectionOrders.*` 及在途第8–12条 PR 不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条 | 预防制止家暴 ∧ 保护家庭成员合法权益 ∧ 维护平等和睦文明家庭关系 ∧ 促进家庭和谐社会稳定 → 立法目的成立。 | `art1_iff`, `art1_negated_iff`, `art1_edges` |
| 第2条 | 家庭成员之间 ∧ 实施列举及类似方式侵害 ∧ 造成身体精神等侵害 → 属于本法家暴；要件不全视为未触发。 | `art2_iff`, `art2_negated_iff`, `art2_edges` |
| 第3条第1款 | 互相帮助 ∧ 互相关爱 ∧ 和睦相处 ∧ 履行家庭义务 → 要求成立。 | `art3_paragraph1_iff`, `art3_paragraph1_negated_iff`, `art3_paragraph1_edges` |
| 第3条第2款 | 国家责任 ∧ 社会责任 ∧ 每个家庭责任 → 共同责任成立。 | `art3_paragraph2_iff`, `art3_paragraph2_negated_iff`, `art3_paragraph2_edges` |
| 第3条第3款 | 属于任何形式家暴 → 国家禁止适用；不属于视为未触发。 | `art3_paragraph3_iff`, `art3_paragraph3_negated_iff`, `art3_paragraph3_edges` |
| 第4条第1款 | 县级以上政府妇儿工作机构 → 组织协调 ∧ 指导督促 ∧ 督促有关部门做好反家暴工作。 | `art4_paragraph1_iff`, `art4_paragraph1_negated_iff`, `art4_paragraph1_edges` |
| 第4条第2款 | 列举主体 → 依照本法和有关法律规定 ∧ 做好反家暴工作。 | `art4_paragraph2_iff`, `art4_paragraph2_negated_iff`, `art4_paragraph2_edges` |
| 第4条第3款 | 各级人民政府 → 给予必要经费保障。 | `art4_paragraph3_iff`, `art4_paragraph3_negated_iff`, `art4_paragraph3_edges` |
| 第5条第1款 | 预防为主 ∧ 教育矫治惩处相结合 → 原则要求成立。 | `art5_paragraph1_iff`, `art5_paragraph1_negated_iff`, `art5_paragraph1_edges` |
| 第5条第2款 | 尊重受害人真实意愿 ∧ 保护当事人隐私 → 要求成立。 | `art5_paragraph2_iff`, `art5_paragraph2_negated_iff`, `art5_paragraph2_edges` |
| 第5条第3款 | 特定群体 ∧ 遭受家庭暴力 → 给予特殊保护；群体身份或家暴事实任一不成立视为未触发。 | `art5_paragraph3_iff`, `art5_paragraph3_negated_iff`, `art5_paragraph3_edges` |
| 第6条第1款 | 家庭美德宣传教育 ∧ 普及反家暴知识 ∧ 增强公民反家暴意识 → 国家职责成立。 | `art6_paragraph1_iff`, `art6_paragraph1_negated_iff`, `art6_paragraph1_edges` |
| 第6条第2款 | 工会共青团妇联残联 ∧ 各自工作范围 → 组织开展家庭美德和反家暴宣传教育。 | `art6_paragraph2_iff`, `art6_paragraph2_negated_iff`, `art6_paragraph2_edges` |
| 第6条第3款 | 广播电视报刊网络等媒体 → 开展家庭美德和反家暴宣传。 | `art6_paragraph3_iff`, `art6_paragraph3_negated_iff`, `art6_paragraph3_edges` |
| 第6条第4款 | 学校幼儿园 → 开展家庭美德和反家暴教育。 | `art6_paragraph4_iff`, `art6_paragraph4_negated_iff`, `art6_paragraph4_edges` |

**未纳入本批。** 第7至38条未在本批；第8–12条已有在途专题 PR，不重复；其余第19、22、27、29、32、35–38条留待后续批次。第2条“等方式”及家庭暴力、家庭成员、特定群体等具体认定，由外部事实或有权解释核定；本批不作为立法缺陷定性。

**适用说明。** 本批 15 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。

**验证。** `lake build CnLaw.Semantics.Social.DomesticViolence.GeneralProvisions`；`python scripts/check_semantics_conformance.py --base origin/main`；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/DomesticViolence/GeneralProvisions.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）；`python scripts/check_anti_false_negative.py --files CnLaw/Semantics/Social/DomesticViolence/GeneralProvisions.lean`（0 blocking）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_023/articles/第001至006条.md`；全国覆盖登记见 [`data/semantic_coverage/domestic-violence-general-provisions.json`](../../../data/semantic_coverage/domestic-violence-general-provisions.json)。

## 《乡村振兴促进法》第五十四条：统筹社会保障与社会救助

《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）第五十四条分三款：第1款规定完善城乡统筹社会保障制度、健全保障机制、支持乡村提高管理服务水平、健全城乡居民基本养老保险待遇确定和基础养老金正常调整机制并确保待遇随经济社会发展逐步提高；第2款规定支持农民参加城乡居民基本养老保险、基本医疗保险，鼓励符合条件的灵活就业人员和农业产业化从业人员参加职工社会保险；第3款规定推进城乡最低生活保障制度统筹发展、提高农村特困人员供养等社会救助水平、加强特定群体关爱服务、支持发展农村普惠型和互助性养老服务。

模块 `CnLaw.Semantics.Economic.RuralRevitalization.SocialSecurity`，命名空间 `CnLaw.Semantics.Economic.RuralRevitalization.SocialSecurity`。与既有 `RuralRevitalization` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第54条第1款 | 五项社会保障任务全部成立 → 第1款要求成立；任一项否定则否定。 | `art54_paragraph1_iff`, `art54_paragraph1_negated_iff`, `art54_paragraph1_edges` |
| 第54条第2款 | 支持农民参保 ∧ 鼓励符合条件人员参加职工社会保险 均成立 → 第2款要求成立。 | `art54_paragraph2_iff`, `art54_paragraph2_negated_iff`, `art54_paragraph2_edges` |
| 第54条第3款 | 四项社会救助与关爱服务任务全部成立 → 第3款要求成立。 | `art54_paragraph3_iff`, `art54_paragraph3_negated_iff`, `art54_paragraph3_edges` |

**未纳入本模块。** 各项任务是否履行、“按照规定”“具备条件”“等社会救助”等内容的认定，均由外部事实或有权解释核定；第2款为支持、鼓励性规范，非强制参保义务。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.RuralRevitalization.SocialSecurity`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/SocialSecurity.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_060/articles/第054条.md`；全国覆盖登记见 [`data/semantic_coverage/rural-revitalization-social-security.json`](../../../data/semantic_coverage/rural-revitalization-social-security.json)。

## 《刑法》第十三条：犯罪的定义

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十三条：一切危害国家主权、领土完整和安全，分裂国家、颠覆人民民主专政的政权和推翻社会主义制度，破坏社会秩序和经济秩序，侵犯国有财产或者劳动群众集体所有的财产，侵犯公民私人所有的财产，侵犯公民的人身权利、民主权利和其他权利，以及其他危害社会的行为，依照法律应当受刑罚处罚的，都是犯罪，但是情节显著轻微危害不大的，不认为是犯罪。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DefinitionOfCrime` · 命名空间 `CnLaw.Semantics.CriminalDefinitionOfCrime`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第13条（危害社会的行为七类） | 第13条所列七类之一（择一） → 属于危害社会的行为；七类均不成立 → 不属于。 | `art13_harmful_act_definition_iff`, `art13_harmful_act_definition_negated_iff`, `art13_harmful_act_definition_edges` |
| 第13条（犯罪的定义） | 危害社会的行为 ∧ 依照法律应当受刑罚处罚 ∧ 不具有“情节显著轻微危害不大” → 属于犯罪。 | `art13_crime_definition_iff`, `art13_crime_definition_negated_iff`, `art13_crime_definition_edges` |
| 第13条但书（不认为是犯罪） | 情节显著轻微 ∧ 危害不大 → 不认为是犯罪。 | `art13_but_book_iff`, `art13_but_book_negated_iff`, `art13_but_book_edges` |

**未纳入本模块。** “情节显著轻微”“危害不大”“依照法律应当受刑罚处罚”的认定，具体罪名的构成要件与第14条、第15条、第16条，均由外部规范或事实核定。

**适用说明。** 第13条危害社会的行为为七类择一（“或者”刻画）；犯罪定义为“危害社会的行为 ∧ 依照法律应当受刑罚处罚 ∧ 但书不成立”的三要件合取；但书为二要件合取（情节显著轻微 ∨ 危害不大? 原文“情节显著轻微危害不大”为并列，模型取合取）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DefinitionOfCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.DefinitionOfCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第013条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-definition-of-crime.json`](../../../data/semantic_coverage/criminal-definition-of-crime.json)。

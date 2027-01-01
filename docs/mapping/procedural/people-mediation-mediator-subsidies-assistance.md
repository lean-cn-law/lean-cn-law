## 《人民调解法》第十六条：调解员误工补贴、医疗生活救助与牺牲抚恤优待

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第十六条规定调解员从事调解工作应给予适当误工补贴；因调解工作致伤致残生活困难时当地人民政府提供必要医疗生活救助；在岗位上牺牲的调解员配偶子女按国家规定享受抚恤优待。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.MediatorSubsidiesAndAssistance`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.MediatorSubsidiesAndAssistance`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第16条第一句（误工补贴） | 调解员从事调解工作给予适当误工补贴 → 要求成立。 | `art16_lost_work_allowance_iff`, `art16_lost_work_allowance_negated_iff`, `art16_lost_work_allowance_edges` |
| 第16条第二句（医疗生活救助） | 不属致伤致残生活困难情形 ∨ 当地人民政府提供必要救助 → 要求成立。 | `art16_medical_living_assistance_iff`, `art16_medical_living_assistance_negated_iff`, `art16_medical_living_assistance_edges` |
| 第16条第三句（牺牲抚恤优待） | 牺牲调解员配偶子女按国家规定享受抚恤优待 → 要求成立。 | `art16_survivor_pension_iff`, `art16_survivor_pension_negated_iff`, `art16_survivor_pension_edges` |

**未纳入本模块。** 调解员身份、致伤致残困难、医疗生活救助及抚恤优待的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分句建模，共用第16条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.MediatorSubsidiesAndAssistance`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/MediatorSubsidiesAndAssistance.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第016条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-mediator-subsidies-assistance.json`](../../../data/semantic_coverage/people-mediation-mediator-subsidies-assistance.json)。

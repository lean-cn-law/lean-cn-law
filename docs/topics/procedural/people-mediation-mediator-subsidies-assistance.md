# 调解员误工补贴、医疗生活救助与牺牲抚恤优待：人民调解法第16条

[English](../../en/topics/procedural/people-mediation-mediator-subsidies-assistance.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/MediatorSubsidiesAndAssistance.lean) · [映射分片](../../mapping/procedural/people-mediation-mediator-subsidies-assistance.md)

《人民调解法》第16条规定调解员误工补贴、致伤致残医疗生活救助及牺牲调解员配偶子女抚恤优待。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：调解员身份、致伤致残困难、救助及抚恤优待的具体认定。

## 模型核到的边界

- **第一句**：调解员从事调解工作给予适当误工补贴。
- **第二句**：致伤致残生活困难 → 当地人民政府提供必要医疗、生活救助（条件式）。
- **第三句**：牺牲调解员配偶子女按国家规定享受抚恤优待。

## 算例与边界

- 第二句条件否定或条件成立且提供救助时成立；条件成立未提供时否定；条件未定未提供时未定。

## 待法学复核的问题

1. **“适当的误工补贴”**：补贴标准。
2. **“生活发生困难”**：困难认定标准。
3. **“按照国家规定”**：抚恤优待规范体系。

## 范围与验证

- 模型证明的是第16条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.MediatorSubsidiesAndAssistance`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/MediatorSubsidiesAndAssistance.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

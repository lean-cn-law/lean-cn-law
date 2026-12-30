# 违法发放林木采伐许可证罪：刑法第407条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-forestry-felling-permit-abuse.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ForestryFellingPermitAbuseCrime.lean) · [映射分片](../../mapping/criminal/criminal-forestry-felling-permit-abuse.md)

《刑法》第407条规定：林业主管部门的工作人员违反森林法的规定，超过批准的年采伐限额发放林木采伐许可证或者违反规定滥发林木采伐许可证，情节严重，致使森林遭受严重破坏的，处三年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百零七条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“林业主管部门的工作人员”“违反森林法的规定”“批准的年采伐限额”“滥发林木采伐许可证”“情节严重”“森林遭受严重破坏”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第407条（构成要件）**：林业主管部门的工作人员违反森林法的规定 ∧ （超过批准的年采伐限额发放许可证 ∨ 违反规定滥发许可证） ∧ 情节严重 ∧ 致使森林遭受严重破坏 → 构成要件成立。
- **第407条有期徒刑幅度**：三年以下 = 6–36 个月（拘役不在本模型）。

## 算例与边界

- 合取 + 择一：违反森林法且（超限额发放 ∨ 滥发）且情节严重且森林严重破坏 → 成立；任一要件否定 → 否定；超限额发放与滥发均否定 → 否定；一种发放行为未定，其余成立 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“林业主管部门的工作人员”**：范围。
2. **“批准的年采伐限额”**：确定与计算。
3. **“违反规定滥发林木采伐许可证”**：行为形式。
4. **“情节严重”“森林遭受严重破坏”**：认定标准。

## 范围与验证

- 模型证明的是第407条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ForestryFellingPermitAbuseCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ForestryFellingPermitAbuseCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

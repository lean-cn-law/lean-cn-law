# 徇私舞弊不征、少征税款罪：刑法第404条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-tax-underlevy-malpractice.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/TaxUnderlevyMalpracticeCrime.lean) · [映射分片](../../mapping/criminal/criminal-tax-underlevy-malpractice.md)

《刑法》第404条规定：税务机关的工作人员徇私舞弊，不征或者少征应征税款，致使国家税收遭受重大损失的，处五年以下有期徒刑或者拘役；造成特别重大损失的，处五年以上有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百零四条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“税务机关的工作人员”“徇私舞弊”“应征税款”“重大损失”“特别重大损失”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第404条（构成要件）**：税务机关的工作人员徇私舞弊 ∧ （不征应征税款 ∨ 少征应征税款） ∧ 致使国家税收遭受重大损失 → 构成要件成立。
- **第404条（两档法定刑）**：构成要件成立且未造成特别重大损失 → 基本档；构成要件成立且造成特别重大损失 → 加重档；两档互斥。
- **第404条有期徒刑幅度**：基本档五年以下 = 6–60 个月；加重档五年以上有期徒刑依第45条上限十五年为 60–180 个月。

## 算例与边界

- 合取 + 择一：税务机关工作人员徇私舞弊且（不征或少征）且致使重大损失 → 成立；任一件否定 → 否定；有未定 → 未定（例如不征与少征均否定、其余成立 → 否定）。
- 两档互斥：构成要件成立且特别重大损失未定时，两档均为未定。
- 月数边界：6–60 档 5 个月否定、6 与 60 个月成立、61 个月否定；60–180 档 59 个月否定、60 与 180 个月成立、181 个月否定。

## 待法学复核的问题

1. **“税务机关的工作人员”**：范围。
2. **“徇私舞弊”**：行为形式。
3. **“应征税款”**：计算与认定。
4. **“重大损失”“特别重大损失”**：数额标准。
5. **与滥用职权罪等的竞合**：留待法学复核。

## 范围与验证

- 模型证明的是第404条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TaxUnderlevyMalpracticeCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TaxUnderlevyMalpracticeCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 违抗命令、临阵畏缩、作战消极罪：刑法第428条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-commander-disobedience-cowardice.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/CommanderDisobedienceCowardiceCrime.lean) · [映射分片](../../mapping/criminal/criminal-commander-disobedience-cowardice.md)

《刑法》第428条规定：指挥人员违抗命令，临阵畏缩，作战消极，造成严重后果的，处五年以下有期徒刑；致使战斗、战役遭受重大损失或者有其他特别严重情节的，处五年以上有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百二十八条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“指挥人员”“违抗命令”“临阵畏缩”“作战消极”“严重后果”“重大损失”“其他特别严重情节”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第428条（构成要件）**：指挥人员违抗命令 ∧ 临阵畏缩，作战消极 ∧ 造成严重后果 → 构成要件成立。
- **第428条（两档法定刑）**：构成要件成立且不属加重情形 → 基本档；构成要件成立且致使战斗、战役遭受重大损失或者有其他特别严重情节 → 加重档；两档互斥。
- **第428条有期徒刑幅度**：基本档五年以下 = 6–60 个月（无拘役）；加重档五年以上有期徒刑依第45条上限十五年为 60–180 个月。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 两档互斥：构成要件成立且加重情形未定时，两档均为未定。
- 月数边界：6–60 档 5 个月否定、6 与 60 个月成立、61 个月否定；60–180 档 59 个月否定、60 与 180 个月成立、181 个月否定。

## 待法学复核的问题

1. **“指挥人员”**：范围。
2. **“临阵畏缩，作战消极”**：认定标准。
3. **“严重后果”**：认定标准。
4. **“致使战斗、战役遭受重大损失或者有其他特别严重情节”**：两类加重情形的认定。
5. **与战时违抗命令罪（第421条）的界限**：留待法学复核。

## 范围与验证

- 模型证明的是第428条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CommanderDisobedienceCowardiceCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CommanderDisobedienceCowardiceCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

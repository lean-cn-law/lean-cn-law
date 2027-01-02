# 阻碍军人执行职务罪：刑法第426条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-obstructing-military-duties.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ObstructingMilitaryDutiesCrime.lean) · [映射分片](../../mapping/criminal/criminal-obstructing-military-duties.md)

《刑法》第426条规定：以暴力、威胁方法，阻碍指挥人员或者值班、值勤人员执行职务的，处五年以下有期徒刑或者拘役；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。战时从重处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百二十六条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“暴力、威胁方法”“指挥人员”“值班、值勤人员”“执行职务”“情节严重”“情节特别严重”“战时从重”的认定，无期徒刑，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第426条（构成要件）**：以暴力、威胁方法 ∧ 阻碍指挥人员或者值班、值勤人员执行职务 → 构成要件成立。
- **第426条（加重档次）**：构成要件成立 ∧ 情节严重 ∧ 情节特别严重未成立 → 情节严重档；构成要件成立 ∧ 情节严重 ∧ 情节特别严重 → 情节特别严重档；两档互斥。
- **第426条有期徒刑幅度**：基本档五年以下 = 6–60 个月；情节严重档五年以上十年以下 = 60–120 个月；情节特别严重档十年以上有期徒刑依第45条上限十五年为 120–180 个月（无期徒刑不在本模型）。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。
- 两档互斥：构成要件成立且情节特别严重未定时，两档均为未定。
- 月数边界：6–60 档 5 个月否定、6 与 60 个月成立、61 个月否定；60–120 档 59 个月否定、60 与 120 个月成立、121 个月否定；120–180 档 119 个月否定、120 与 180 个月成立、181 个月否定。

## 待法学复核的问题

1. **“暴力、威胁方法”**：范围与程度。
2. **“指挥人员”“值班、值勤人员”**：范围。
3. **“执行职务”**：认定标准。
4. **“情节严重”“情节特别严重”**：认定标准。
5. **“战时从重处罚”**：从重幅度与适用的具体问题（不在本模型）。

## 范围与验证

- 模型证明的是第426条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ObstructingMilitaryDutiesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ObstructingMilitaryDutiesCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

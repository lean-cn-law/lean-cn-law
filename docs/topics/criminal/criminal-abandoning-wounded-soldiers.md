# 战时故意遗弃伤病军人罪：刑法第444条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-abandoning-wounded-soldiers.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbandoningWoundedSoldiersCrime.lean) · [映射分片](../../mapping/criminal/criminal-abandoning-wounded-soldiers.md)

《刑法》第444条规定：在战场上故意遗弃伤病军人，情节恶劣的，对直接责任人员，处五年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百四十四条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“战场”“故意遗弃”“伤病军人”“情节恶劣”“直接责任人员”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第444条（构成要件）**：（在战场上）故意遗弃伤病军人 ∧ 情节恶劣 → 构成要件成立（处罚对象为直接责任人员）。
- **第444条有期徒刑幅度**：五年以下 = 6–60 个月（本条法定刑仅设“五年以下有期徒刑”）。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 月数边界：5 个月否定、6 与 60 个月成立、61 个月否定。

## 待法学复核的问题

1. **“战场”**：范围。
2. **“故意遗弃”**：行为形式与主观故意认定。
3. **“伤病军人”**：范围。
4. **“情节恶劣”**：认定标准。
5. **“直接责任人员”**：范围。

## 范围与验证

- 模型证明的是第444条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbandoningWoundedSoldiersCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbandoningWoundedSoldiersCrime.lean --check-downstream`：生成 23 个候选（23 有效、0 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

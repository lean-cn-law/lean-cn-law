# 非法使用窃听、窃照专用器材：刑法第284条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-eavesdropping-equipment.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/EavesdroppingEquipmentCrime.lean) · [映射分片](../../mapping/criminal/criminal-eavesdropping-equipment.md)

《刑法》第284条规定：非法使用窃听、窃照专用器材，造成严重后果的，处二年以下有期徒刑、拘役或者管制。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百八十四条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“窃听、窃照专用器材”“非法使用”“造成严重后果”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第284条（构成要件）**：非法使用窃听、窃照专用器材 ∧ 造成严重后果 → 构成要件成立。
- **第284条有期徒刑幅度**：二年以下为 6–24 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。

## 算例与边界

- 二要件均成立 → 构成要件成立；任一否定 → 否定；某一要件未定而另一成立 → 未定。
- 月数边界：5 个月否定、6 与 24 个月成立、25 个月否定。

## 待法学复核的问题

1. **“窃听、窃照专用器材”**：器材范围的认定（含专用间谍器材的区分）。
2. **“非法使用”**：合法使用与非法使用的界限。
3. **“造成严重后果”**：严重后果的认定标准。

## 范围与验证

- 模型证明的是第284条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EavesdroppingEquipmentCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EavesdroppingEquipmentCrime.lean --check-downstream`：生成 19 个候选（19 有效、0 无效），拦截 19/19，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

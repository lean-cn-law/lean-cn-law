# 私放俘虏罪：刑法第447条的两档法定刑与有期徒刑幅度

[English](../../en/topics/criminal/criminal-releasing-pow.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ReleasingPowCrime.lean) · [映射分片](../../mapping/criminal/criminal-releasing-pow.md)

《刑法》第447条规定：私放俘虏的，处五年以下有期徒刑；私放重要俘虏、私放俘虏多人或者有其他严重情节的，处五年以上有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百四十七条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“私放俘虏”“重要俘虏”“私放俘虏多人”“其他严重情节”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第447条（两档法定刑）**：私放俘虏且无重要俘虏、多人或严重情节 → 基本档；私放俘虏且私放重要俘虏、私放俘虏多人或者有其他严重情节 → 加重档；两档互斥。
- **第447条有期徒刑幅度**：基本档五年以下 = 6–60 个月；加重档五年以上 = 60–180 个月（第45条十五年上限）。

## 算例与边界

- 两档互斥：私放俘虏成立且加重情节未定时，两档均为未定。
- 月数边界：6–60 档 5 个月否定、6 与 60 个月成立、61 个月否定；60–180 档 59 个月否定、60 与 180 个月成立、181 个月否定。

## 待法学复核的问题

1. **“私放俘虏”**：行为形式。
2. **“重要俘虏”“俘虏多人”**：认定标准。
3. **“其他严重情节”**：认定标准。
4. **加重档上限**：按第45条十五年一般上限核定，是否另有特别规定留待复核。

## 范围与验证

- 模型证明的是第447条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ReleasingPowCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ReleasingPowCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

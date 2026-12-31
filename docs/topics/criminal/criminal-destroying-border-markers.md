# 故意破坏界碑、界桩、永久性测量标志罪：刑法第323条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-destroying-border-markers.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/DestroyingBorderMarkersCrime.lean) · [映射分片](../../mapping/criminal/criminal-destroying-border-markers.md)

《刑法》第323条规定：故意破坏国家边境的界碑、界桩或者永久性测量标志的，处三年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十三条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“国家边境的界碑、界桩”“永久性测量标志”“故意破坏”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第323条（构成要件）**：故意破坏国家边境的界碑、界桩 ∨ 故意破坏永久性测量标志 → 构成要件成立。
- **第323条有期徒刑幅度**：三年以下 = 6–36 个月（拘役不在本模型）。

## 算例与边界

- 择一要件：任一对象被故意破坏 → 成立；两种对象均否定 → 否定；一种未定、另一种否定 → 未定；一种未定、另一成立 → 成立。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“国家边境的界碑、界桩”**：对象范围。
2. **“永久性测量标志”**：范围与认定。
3. **“故意破坏”**：行为形式与严重程度要求。
4. **与故意损毁财物等罪的关系**：竞合处理留待法学复核。

## 范围与验证

- 模型证明的是第323条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DestroyingBorderMarkersCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DestroyingBorderMarkersCrime.lean --check-downstream`：生成 19 个候选（19 有效、0 无效），拦截 19/19，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

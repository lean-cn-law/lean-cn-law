# 抗税罪：刑法第202条的构成要件、有期徒刑与罚金倍数幅度

[English](../../en/topics/criminal/criminal-tax-resistance.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/TaxResistanceCrime.lean) · [映射分片](../../mapping/criminal/criminal-tax-resistance.md)

《刑法》第202条规定：以暴力、威胁方法拒不缴纳税款的，处三年以下有期徒刑或者拘役，并处拒缴税款一倍以上五倍以下罚金；情节严重的，处三年以上七年以下有期徒刑，并处拒缴税款一倍以上五倍以下罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百零二条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“暴力、威胁方法”“拒不缴纳税款”“情节严重”的认定，拘役，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第202条（构成要件）**：以暴力、威胁方法 ∧ 拒不缴纳税款 → 构成要件成立。
- **第202条（两档法定刑）**：构成要件成立且情节未达严重 → 基本档；构成要件成立且情节严重 → 加重档；两档互斥。
- **第202条有期徒刑幅度**：基本档三年以下 = 6–36 个月；加重档三年以上七年以下 = 36–84 个月。
- **第202条罚金倍数幅度**：拒缴税款 ≤ 罚金 ∧ 罚金 ≤ 5 × 拒缴税款（一倍以上五倍以下，含两端，以分为单位）。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。
- 两档互斥：构成要件成立且情节严重未定时，两档均为未定。
- 月数边界：6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定；36–84 档 35 个月否定、36 与 84 个月成立、85 个月否定。
- 罚金倍数：以拒缴税款 100,000 元（10,000,000 分）为例，9,999,999 分否定、10,000,000 分（1 倍）成立、50,000,000 分（5 倍）成立、50,000,001 分否定。

## 待法学复核的问题

1. **“暴力、威胁方法”**：范围与程度。
2. **“拒不缴纳税款”**：认定标准。
3. **“情节严重”**：认定标准。
4. **与逃避追缴欠税罪（第203条）的界限**：留待法学复核。

## 范围与验证

- 模型证明的是第202条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TaxResistanceCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TaxResistanceCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

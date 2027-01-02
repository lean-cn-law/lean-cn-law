# 从重处罚、从轻处罚在法定刑限度以内判处：刑法第62条的二要件

[English](../../en/topics/criminal/criminal-sentencing-within-range.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/SentencingWithinRangeCrime.lean) · [映射分片](../../mapping/criminal/criminal-sentencing-within-range.md)

《刑法》第62条规定：犯罪分子具有本法规定的从重处罚、从轻处罚情节的，应当在法定刑的限度以内判处刑罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第六十二条。
- 与既有模块不重复。
- 未纳入：“本法规定的从重处罚、从轻处罚情节”的具体范围与“法定刑的限度”的具体幅度，第63条减轻处罚与第61条量刑根据。

## 模型核到的边界

- **第62条（从重、从轻在法定刑限度以内）**：具有本法规定的从重处罚、从轻处罚情节 ∧ 在法定刑的限度以内判处刑罚 → 第62条的要求获得满足。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。

## 待法学复核的问题

1. **“本法规定的从重处罚、从轻处罚情节”**：具体条文范围。
2. **“法定刑的限度”**：与具体罪名法定刑幅度的衔接。
3. **与第63条减轻处罚的界限**：留待法学复核。

## 范围与验证

- 模型证明的是第62条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SentencingWithinRangeCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SentencingWithinRangeCrime.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 罪责刑相适应原则：刑法第5条的二要件

[English](../../en/topics/criminal/criminal-proportionality.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ProportionalityCrime.lean) · [映射分片](../../mapping/criminal/criminal-proportionality.md)

《刑法》第5条规定：刑罚的轻重，应当与犯罪分子所犯罪行和承担的刑事责任相适应。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第五条。
- 与既有模块不重复。
- 未纳入：“所犯罪行”“所承担的刑事责任”的认定与宣告刑裁量，第61条量刑根据与具体罪名法定刑。

## 模型核到的边界

- **第5条（罪责刑相适应）**：刑罚的轻重与犯罪分子所犯罪行相适应 ∧ 与犯罪分子所承担的刑事责任相适应 → 第5条罪责刑相适应的要求获得满足。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。

## 待法学复核的问题

1. **“所犯罪行”**：认定范围。
2. **“所承担的刑事责任”**：认定标准（与第61条量刑根据的衔接）。
3. **刑罚轻重**：比较标准。

## 范围与验证

- 模型证明的是第5条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProportionalityCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ProportionalityCrime.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

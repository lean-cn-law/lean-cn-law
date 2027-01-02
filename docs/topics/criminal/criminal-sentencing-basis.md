# 量刑的根据：刑法第61条的四项要素

[English](../../en/topics/criminal/criminal-sentencing-basis.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/SentencingBasisCrime.lean) · [映射分片](../../mapping/criminal/criminal-sentencing-basis.md)

《刑法》第61条规定：对于犯罪分子决定刑罚的时候，应当根据犯罪的事实、犯罪的性质、情节和对于社会的危害程度，依照本法的有关规定判处。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第六十一条。
- 与既有模块不重复。
- 未纳入：“犯罪的事实”“犯罪的性质”“情节”“对于社会的危害程度”的认定，“依照本法的有关规定”的具体条文适用。

## 模型核到的边界

- **第61条（量刑根据）**：决定刑罚时根据犯罪的事实 ∧ 犯罪的性质 ∧ 情节 ∧ 对于社会的危害程度 → 第61条量刑根据的要求获得满足。

## 算例与边界

- 四要素合取：任一要素否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“犯罪的事实”**：认定范围。
2. **“犯罪的性质”**：认定标准。
3. **“情节”**：认定标准（与第62条、第63条的衔接）。
4. **“对于社会的危害程度”**：认定标准。

## 范围与验证

- 模型证明的是第61条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SentencingBasisCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SentencingBasisCrime.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

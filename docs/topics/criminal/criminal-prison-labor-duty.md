# 有期徒刑、无期徒刑的执行与参加劳动：刑法第46条的二要件

[English](../../en/topics/criminal/criminal-prison-labor-duty.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PrisonLaborDutyCrime.lean) · [映射分片](../../mapping/criminal/criminal-prison-labor-duty.md)

《刑法》第46条规定：被判处有期徒刑、无期徒刑的犯罪分子，在监狱或者其他执行场所执行；凡有劳动能力的，都应当参加劳动，接受教育和改造。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四十六条。
- 与既有总则模块不重复。
- 未纳入：“被判处有期徒刑、无期徒刑”“有劳动能力”“接受教育和改造”的认定，在监狱或者其他执行场所执行的具体安排，劳动与教育改造的具体形式。

## 模型核到的边界

- **第46条（参加劳动、接受教育和改造）**：被判处有期徒刑、无期徒刑 ∧ 有劳动能力的 → 应当参加劳动，接受教育和改造。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。

## 待法学复核的问题

1. **“有劳动能力”**：认定标准。
2. **“接受教育和改造”**：内容与形式。
3. **劳动报酬与第43条拘役劳动报酬的区别**：留待法学复核。

## 范围与验证

- 模型证明的是第46条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrisonLaborDutyCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrisonLaborDutyCrime.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

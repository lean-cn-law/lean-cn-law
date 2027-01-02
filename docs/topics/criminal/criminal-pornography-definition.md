# 淫秽物品的定义与排除：刑法第367条的三项规则

[English](../../en/topics/criminal/criminal-pornography-definition.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PornographyDefinitionCrime.lean) · [映射分片](../../mapping/criminal/criminal-pornography-definition.md)

《刑法》第367条规定：本法所称淫秽物品，是指具体描绘性行为或者露骨宣扬色情的诲淫性的书刊、影片、录像带、录音带、图片及其他淫秽物品。有关人体生理、医学知识的科学著作不是淫秽物品。包含有色情内容的有艺术价值的文学、艺术作品不视为淫秽物品。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百六十七条。
- 与既有模块不重复。
- 未纳入：“具体描绘性行为或者露骨宣扬色情”“诲淫性”“有关人体生理、医学知识”“有艺术价值”的认定，第363条至第366条各罪的构成要件与量刑。

## 模型核到的边界

- **第367条第一款（定义）**：具体描绘性行为或者露骨宣扬色情 ∧ 诲淫性的书刊、影片、录像带、录音带、图片及其他淫秽物品 → 属于淫秽物品。
- **第367条第二款（科学著作排除）**：有关人体生理、医学知识 ∧ 科学著作 → 不是淫秽物品。
- **第367条第三款（艺术作品排除）**：文学、艺术作品 ∧ 有艺术价值 ∧ 包含有色情内容 → 不视为淫秽物品。

## 算例与边界

- 第一款二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。
- 第二款二要件合取、第三款三要件合取同理。

## 待法学复核的问题

1. **“具体描绘性行为或者露骨宣扬色情”**：认定标准。
2. **“诲淫性”**：认定标准。
3. **“有关人体生理、医学知识的科学著作”**：范围。
4. **“有艺术价值的文学、艺术作品”**：认定标准。

## 范围与验证

- 模型证明的是第367条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PornographyDefinitionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PornographyDefinitionCrime.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 立法目的与依据（宣示性条款）：刑法第1条

[English](../../en/topics/criminal/criminal-legislative-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/LegislativePurposeCrime.lean) · [映射分片](../../mapping/criminal/criminal-legislative-purpose.md)

《刑法》第1条规定：为了惩罚犯罪，保护人民，根据宪法，结合我国同犯罪作斗争的具体经验及实际情况，制定本法。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一条。
- 与既有模块不重复。
- 未纳入：定罪处刑后果；“惩罚犯罪”“保护人民”“根据宪法”“具体经验及实际情况”的解释性认定，第2条刑法任务、第3条至第5条基本原则与具体条文。

## 模型核到的边界

- **第1条（立法目的与依据，宣示性）**：惩罚犯罪 ∧ 保护人民 ∧ 根据宪法 ∧ 结合我国同犯罪作斗争的具体经验及实际情况 → 第1条规定制定本法的目的与依据要件成立。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **宣示性条款是否适合以合取模型核验**：留待法学复核。
2. **“惩罚犯罪”“保护人民”**：解释性内容。
3. **“结合具体经验及实际情况”**：认定。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LegislativePurposeCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.LegislativePurposeCrime.lean --check-downstream`：生成 13 个候选（13 有效、0 无效），拦截 13/13，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

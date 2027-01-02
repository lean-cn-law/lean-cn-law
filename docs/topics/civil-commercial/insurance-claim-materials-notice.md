# 索赔证明资料的提供与补正通知：保险法第22条

[English](../../en/topics/civil-commercial/insurance-claim-materials-notice.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Insurance/ClaimMaterialsAndNotice.lean) · [映射分片](../../mapping/civil-commercial/insurance-claim-materials-notice.md)

《保险法》第22条规定索赔时投保人、被保险人或者受益人提供其所能提供的有关证明和资料的义务，以及保险人对不完整资料及时一次性通知补充的义务。

## 法源与范围

- 《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）。
- 分款建模，彼此不重复。
- 未纳入：各项事实与法律概念的具体认定。

## 模型核到的边界

- **第22条第1款**：保险事故发生 ∧ 按照保险合同请求赔偿或者给付保险金 ∧ 提供其所能提供的有关证明和资料。
- **第22条第2款**：保险人按照合同约定认为证明和资料不完整 ∧ 及时一次性通知补充提供。

## 算例与边界

- 第1款三要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。
- 第2款两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“其所能提供的”**：举证能力与客观范围。
2. **“及时一次性通知”**：及时性标准及多次要求补充的后果。

## 范围与验证

- 模型证明的是第22条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.ClaimMaterialsAndNotice`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ClaimMaterialsAndNotice.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

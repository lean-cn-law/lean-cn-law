# 拒绝赔付通知及理由说明：保险法第24条

[English](../../en/topics/civil-commercial/insurance-refusal-notice.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Insurance/RefusalNotice.lean) · [映射分片](../../mapping/civil-commercial/insurance-refusal-notice.md)

《保险法》第24条规定，保险人依照第23条作出核定后，对不属于保险责任的，应自作出核定之日起三日内向被保险人或者受益人发出拒绝赔偿或者拒绝给付保险金通知书，并说明理由。

## 法源与范围

- 《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）。
- 与既有模块不重复。
- 未纳入：核定、责任归属、通知与理由的具体认定；三日期限以精确整数天数表达。

## 模型核到的边界

- **第24条**：依照第23条作出核定 ∧ 不属于保险责任 ∧ 三日内（`daysSinceAssessment ≤ 3`）∧ 发出拒绝赔付通知书 ∧ 说明理由。

## 算例与边界

- 第3日成立、第4日否定；核定、责任归属、通知或理由任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“自作出核定之日起三日内”**：起算日及送达方式。
2. **“说明理由”**：理由的具体程度与补正。

## 范围与验证

- 模型证明的是第24条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.RefusalNotice`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/RefusalNotice.lean --check-downstream`：生成 21 个候选（21 有效、0 无效），拦截 21/21，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 领馆成员的行动和旅行自由：领事特权与豁免条例第7条

[English](../../en/topics/constitutional/consular-privileges-freedom-movement.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/FreedomOfMovement.lean) · [映射分片](../../mapping/constitutional/consular-privileges-freedom-movement.md)

《领事特权与豁免条例》第7条规定领馆成员在中国境内有行动和旅行的自由，中国政府规定禁止或者限制进入的区域除外。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 与既有 `ConsularPrivileges` 模块不重复。
- 未纳入：领馆成员范围、行动旅行自由与禁止限制区域的具体认定。

## 模型核到的边界

- **第7条**：领馆成员有行动和旅行自由 ∧ 不属于中国政府规定禁止或者限制进入的区域。

## 算例与边界

- 自由成立且不在禁限区域时成立；自由否定或位于禁限区域时否定；自由成立且禁限区域状态未定时未定。

## 待法学复核的问题

1. **“禁止或者限制进入的区域”**：区域范围与公告形式。
2. **“领馆成员”**：范围与后条定义一致。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.FreedomOfMovement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/FreedomOfMovement.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

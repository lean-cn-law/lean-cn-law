# 毗连区管制权：领海及毗连区法第13条

[English](../../en/topics/constitutional/territorial-sea-contiguous-control.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/TerritorialSea/ContiguousZoneControlRights.lean) · [映射分片](../../mapping/constitutional/territorial-sea-contiguous-control.md)

《领海及毗连区法》第13条规定：中华人民共和国有权在毗连区内，为防止和惩处在其陆地领土、内水或者领海内违反有关安全、海关、财政、卫生或者入境出境管理的法律、法规的行为行使管制权。

## 法源与范围

- 《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）。
- 与既有 `TerritorialSea` 模块不重复。
- 未纳入：管制权与所列违法行为的认定。

## 模型核到的边界

- **第13条**：中国在毗连区内行使管制权 ∧ 为防止惩处在中国陆地领土、内水或领海内违反安全、海关、财政、卫生或入境出境管理法律法规的行为。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“管制权”**：具体可采取的措施。
2. **“入境出境管理”**：与出入境管理法衔接。

## 范围与验证

- 模型证明的是第13条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ContiguousZoneControlRights`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/TerritorialSea/ContiguousZoneControlRights.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 体育资金管理与禁止侵占挪用：体育法第79条

[English](../../en/topics/administrative/sports-funds-supervision.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsFundsSupervision.lean) · [映射分片](../../mapping/administrative/sports-funds-supervision.md)

《体育法》第79条规定：国家有关部门应当加强对体育资金的管理，任何单位和个人不得侵占、挪用、截留、克扣、私分体育资金。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：资金管理与禁止行为的认定。

## 模型核到的边界

- **第79条**：国家有关部门加强对体育资金的管理 ∧ 不存在侵占、挪用、截留、克扣、私分体育资金。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“侵占、挪用、截留、克扣、私分”**：与职务违法犯罪的衔接。
2. **“有关部门”**：监管主体清单。

## 范围与验证

- 模型证明的是第79条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

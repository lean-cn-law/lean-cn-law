# 立法目的：体育法第1条

[English](../../en/topics/administrative/sports-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/Purpose.lean) · [映射分片](../../mapping/administrative/sports-purpose.md)

《体育法》第1条规定：为了促进体育事业，弘扬中华体育精神，培育中华体育文化，发展体育运动，增强人民体质，根据宪法，制定本法。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：各项立法目的与宪法依据的具体认定。

## 模型核到的边界

- **第1条**：促进体育事业 ∧ 弘扬中华体育精神 ∧ 培育中华体育文化 ∧ 发展体育运动 ∧ 增强人民体质 ∧ 根据宪法。

## 算例与边界

- 六要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“中华体育精神”“中华体育文化”**：内涵。
2. **六项目的之间关系**：是否均为独立要件。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

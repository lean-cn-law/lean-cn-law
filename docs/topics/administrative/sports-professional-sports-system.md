# 职业体育发展体系与俱乐部治理：体育法第72条

[English](../../en/topics/administrative/sports-professional-sports-system.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/ProfessionalSportsSystem.lean) · [映射分片](../../mapping/administrative/sports-professional-sports-system.md)

《体育法》第72条规定：国家完善职业体育发展体系，拓展职业体育发展渠道，支持运动员、教练员职业化发展，提高职业体育的成熟度和规范化水平。职业体育俱乐部应当健全内部治理机制，完善法人治理结构，充分发挥其市场主体作用。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：发展体系、渠道、职业化、成熟度规范化及俱乐部治理的具体认定。

## 模型核到的边界

- **第72条**：完善发展体系 ∧ 拓展发展渠道 ∧ 支持职业化发展 ∧ 提高成熟度规范化水平 ∧ 俱乐部健全内部治理 ∧ 完善法人治理结构 ∧ 发挥市场主体作用。

## 算例与边界

- 七要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“职业化发展”**：运动员、教练员职业身份认定。
2. **“法人治理结构”**：俱乐部法人形式与监管。

## 范围与验证

- 模型证明的是第72条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 体育运动水平、教练员职称与裁判员技术等级制度：体育法第48条

[English](../../en/topics/administrative/sports-rank-systems.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsRankSystems.lean) · [映射分片](../../mapping/administrative/sports-rank-systems.md)

《体育法》第48条规定：国家实行体育运动水平等级、教练员职称等级和裁判员技术等级制度。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：各等级制度的具体认定。

## 模型核到的边界

- **第48条**：实行体育运动水平等级制度 ∧ 教练员职称等级制度 ∧ 裁判员技术等级制度。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“体育运动水平等级”**：等级划分与授予主体。
2. **“教练员职称”“裁判员技术等级”**：与既有职称制度的衔接。

## 范围与验证

- 模型证明的是第48条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsRankSystems`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsRankSystems.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

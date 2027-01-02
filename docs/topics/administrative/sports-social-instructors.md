# 社会体育指导员制度：体育法第19条

[English](../../en/topics/administrative/sports-social-instructors.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SocialSportsInstructors.lean) · [映射分片](../../mapping/administrative/sports-social-instructors.md)

《体育法》第19条规定：国家实行社会体育指导员制度。社会体育指导员对全民健身活动进行指导。社会体育指导员管理办法由国务院体育行政部门规定。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：社会体育指导员资格、指导活动及管理办法的具体认定。

## 模型核到的边界

- **第19条**：实行社会体育指导员制度 ∧ 社会体育指导员对全民健身活动进行指导 ∧ 国务院体育行政部门规定社会体育指导员管理办法。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“社会体育指导员”**：资格类别与认定。
2. **“管理办法”**：与《社会体育指导员管理办法》的衔接。

## 范围与验证

- 模型证明的是第19条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

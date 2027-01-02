# 体育运动中的反兴奋剂禁止：体育法第53条

[English](../../en/topics/administrative/sports-anti-doping-prohibition.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/AntiDopingProhibition.lean) · [映射分片](../../mapping/administrative/sports-anti-doping-prohibition.md)

《体育法》第53条规定：国家提倡健康文明、公平竞争的体育运动，禁止在体育运动中使用兴奋剂。任何组织和个人不得组织、强迫、欺骗、教唆、引诱体育运动参加者在体育运动中使用兴奋剂，不得向体育运动参加者提供或者变相提供兴奋剂。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：兴奋剂与禁止行为的具体认定。

## 模型核到的边界

- **第53条**：提倡健康文明、公平竞争的体育运动 ∧ 未使用兴奋剂 ∧ 未组织强迫欺骗教唆引诱使用 ∧ 未提供或变相提供兴奋剂。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“兴奋剂”**：目录清单与认定机构。
2. **“变相提供”**：情形与证明标准。

## 范围与验证

- 模型证明的是第53条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

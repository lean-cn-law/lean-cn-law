# 反兴奋剂机构：体育法第57条

[English](../../en/topics/administrative/sports-anti-doping-agency.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/AntiDopingAgency.lean) · [映射分片](../../mapping/administrative/sports-anti-doping-agency.md)

《体育法》第57条规定：国家设立反兴奋剂机构。反兴奋剂机构及其检查人员依照法定程序开展检查，有关单位和人员应当予以配合，任何单位和个人不得干涉。反兴奋剂机构依法公开反兴奋剂信息，并接受社会监督。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：检查程序、配合、干涉与信息公开监督的具体认定。

## 模型核到的边界

- **第57条**：设立反兴奋剂机构 ∧ 依法定程序开展检查 ∧ 配合检查 ∧ 无干涉 ∧ 依法公开信息 ∧ 接受社会监督。

## 算例与边界

- 六要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“法定程序”**：取样、检测程序与正当程序。
2. **“不得干涉”**：干涉的认定与救济。

## 范围与验证

- 模型证明的是第57条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingAgency`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingAgency.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

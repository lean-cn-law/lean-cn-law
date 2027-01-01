# 鼓励和支持代表性项目的传承、传播：非物质文化遗产法第28条

[English](../../en/topics/administrative/intangible-heritage-representative-items-encouragement.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/RepresentativeItemsEncouragement.lean) · [映射分片](../../mapping/administrative/intangible-heritage-representative-items-encouragement.md)

《非物质文化遗产法》第28条规定国家鼓励和支持开展非物质文化遗产代表性项目的传承、传播。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 与既有 `IntangibleHeritage` 模块不重复。
- 未纳入：鼓励支持举措及传承传播的具体认定。

## 模型核到的边界

- **第28条**：国家鼓励和支持开展代表性项目的传承、传播。

## 算例与边界

- 单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“代表性项目”**：名录制度与代表性项目认定。
2. **“传承、传播”**：两种活动的区分与措施。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.RepresentativeItemsEncouragement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/RepresentativeItemsEncouragement.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 保存与保护措施：非物质文化遗产法第3条

[English](../../en/topics/administrative/intangible-heritage-preservation-protection.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/PreservationAndProtectionMeasures.lean) · [映射分片](../../mapping/administrative/intangible-heritage-preservation-protection.md)

《非物质文化遗产法》第3条规定国家对非遗采取认定、记录、建档等措施予以保存，对体现优秀传统文化且有历史、文学、艺术、科学价值的非遗采取传承、传播等措施予以保护。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 分句建模，共用第3条完整引文。
- 未纳入：各项价值、措施与保存保护行为的具体认定。

## 模型核到的边界

- **保存**：国家采取认定、记录、建档等措施 ∧ 予以保存。
- **保护**：体现优秀传统文化 ∧ 有历史、文学、艺术、科学价值 ∧ 采取传承、传播等措施。

## 算例与边界

- 保存两要件、保护三要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“历史、文学、艺术、科学价值”**：价值判断主体与标准。
2. **“保存”与“保护”**：措施类型与衔接。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.PreservationAndProtectionMeasures`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/PreservationAndProtectionMeasures.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

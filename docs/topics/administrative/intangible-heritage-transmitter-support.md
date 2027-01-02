# 支持代表性传承人的措施：非物质文化遗产法第30条

[English](../../en/topics/administrative/intangible-heritage-transmitter-support.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/TransmitterSupportMeasures.lean) · [映射分片](../../mapping/administrative/intangible-heritage-transmitter-support.md)

《非物质文化遗产法》第30条规定县级以上人民政府文化主管部门根据需要采取提供传承场所、经费资助、支持公益性活动或其他措施，支持代表性传承人开展传承、传播活动。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 与既有 `IntangibleHeritage` 模块不重复。
- 未纳入：文化主管部门、根据需要支持及四项措施的具体认定。

## 模型核到的边界

- **第30条**：县级以上人民政府文化主管部门 ∧ 根据需要支持代表性传承人 ∧ 采取四项措施之一。

## 算例与边界

- 主体资格与根据需要支持均成立时：四项措施至少一项成立 → 成立；四项措施均否定 → 否定；四项措施均未成立且部分措施未定时未定；主体或支持要件否定 → 否定。

## 待法学复核的问题

1. **“根据需要”**：判断主体与标准。
2. **第(一)(二)项“必要”**：场所与经费的认定。
3. **第(四)项兜底**：其他措施范围。

## 范围与验证

- 模型证明的是第30条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.TransmitterSupportMeasures`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/TransmitterSupportMeasures.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

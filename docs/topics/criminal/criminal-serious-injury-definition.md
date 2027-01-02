# 重伤的定义：刑法第95条的三类情形

[English](../../en/topics/criminal/criminal-serious-injury-definition.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/SeriousInjuryDefinitionCrime.lean) · [映射分片](../../mapping/criminal/criminal-serious-injury-definition.md)

《刑法》第95条规定：本法所称重伤，是指有下列情形之一的伤害：（一）使人肢体残废或者毁人容貌的；（二）使人丧失听觉、视觉或者其他器官机能的；（三）其他对于人身健康有重大伤害的。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十五条。
- 与既有总则模块不重复。
- 未纳入：“肢体残废或者毁人容貌”“丧失听觉、视觉或者其他器官机能”“其他对于人身健康有重大伤害”的认定，伤情鉴定标准的具体适用。

## 模型核到的边界

- **第95条（重伤）**：属于使人肢体残废或者毁人容貌、使人丧失听觉、视觉或者其他器官机能、其他对于人身健康有重大伤害情形之一的 → 属于重伤。

## 算例与边界

- 三类择一：任一情形成立 → 属于重伤；三种均否定 → 不属于；一项未定、其余否定 → 未定。

## 待法学复核的问题

1. **“肢体残废或者毁人容貌”**：范围。
2. **“丧失听觉、视觉或者其他器官机能”**：范围。
3. **“其他对于人身健康有重大伤害”**：具体认定标准。

## 范围与验证

- 模型证明的是第95条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SeriousInjuryDefinitionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SeriousInjuryDefinitionCrime.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

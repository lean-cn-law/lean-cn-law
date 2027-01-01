# 立法目的：黑土地保护法第1条

[English](../../en/topics/ecology/black-soil-legislative-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/LegislativePurpose.lean) · [映射分片](../../mapping/ecology/black-soil-legislative-purpose.md)

《黑土地保护法》第1条规定立法目的：保护黑土地资源、稳步恢复提升基础地力、促进资源可持续利用、维护生态平衡、保障国家粮食安全。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：五项立法目的实现情况的具体认定。

## 模型核到的边界

- **第1条**：保护黑土地资源 ∧ 稳步恢复提升黑土地基础地力 ∧ 促进资源可持续利用 ∧ 维护生态平衡 ∧ 保障国家粮食安全。

## 算例与边界

- 五项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **立法目的条款的可裁判性**：第1条能否单独作为解释或裁判依据。
2. **“保障国家粮食安全”**：与黑土地保护考核目标的衔接。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.LegislativePurpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/LegislativePurpose.lean --check-downstream`：生成 17 个候选（17 有效、0 无效），拦截 17/17，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

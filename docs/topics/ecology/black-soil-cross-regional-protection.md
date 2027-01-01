# 粮食主销区参与与跨区域投入保护机制：黑土地保护法第24条

[English](../../en/topics/ecology/black-soil-cross-regional-protection.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/CrossRegionalProtection.lean) · [映射分片](../../mapping/ecology/black-soil-cross-regional-protection.md)

《黑土地保护法》第24条规定鼓励粮食主销区通过经济合作方式参与黑土地保护，并建立健全跨区域投入保护机制。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：粮食主销区、四省区、经济合作方式及跨区域机制的具体认定。

## 模型核到的边界

- **第24条**：鼓励粮食主销区通过资金支持、与四省区建立稳定粮食购销关系等经济合作方式参与黑土地保护 ∧ 建立健全黑土地跨区域投入保护机制。

## 算例与边界

- 两项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“粮食主销区”**：范围界定及与粮食安全保障法主销区定义衔接。
2. **“跨区域投入保护机制”**：资金投入、利益补偿及与生态保护补偿制度衔接。

## 范围与验证

- 模型证明的是第24条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.CrossRegionalProtection`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/CrossRegionalProtection.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

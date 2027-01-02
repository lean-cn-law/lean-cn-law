# 法定用语含义：环境保护税法第25条

[English](../../en/topics/economic/environmental-tax-definitions.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxDefinitions.lean) · [映射分片](../../mapping/economic/environmental-tax-definitions.md)

《环境保护税法》第25条界定污染当量、排污系数和物料衡算，并规定同一介质相同污染当量的不同污染物污染程度基本相当。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：各项定义在具体个案中的适用与量化。

## 模型核到的边界

- **第25条**：污染当量定义 ∧ 同一介质相同当量污染程度基本相当 ∧ 排污系数定义 ∧ 物料衡算定义。

## 算例与边界

- 四项定义内容全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“同一介质相同污染当量的不同污染物，其污染程度基本相当”**：是解释性说明还是规范性拟制。
2. **“正常技术经济和管理条件”**：排污系数适用前提的判断。

## 范围与验证

- 模型证明的是第25条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDefinitions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxDefinitions.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

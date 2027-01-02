# 海洋工程排污的申报缴纳办法：环境保护税法第22条

[English](../../en/topics/economic/environmental-tax-marine-engineering.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxMarineEngineering.lean) · [映射分片](../../mapping/economic/environmental-tax-marine-engineering.md)

《环境保护税法》第22条规定海洋工程向我国管辖海域排放应税污染物的，申报缴纳环境保护税的具体办法由国务院税务主管部门会同国务院生态环境主管部门规定。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：海洋工程、管辖海域、应税污染物范围与具体办法的认定。

## 模型核到的边界

- **第22条**：从事海洋工程向我国管辖海域排放应税污染物情形下，具体办法由国务院税务主管部门会同国务院生态环境主管部门规定。

## 算例与边界

- 情形不成立时视为未触发而成立；情形成立且两部门规定均成立时成立；情形成立而任一主体规定否定时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“中华人民共和国管辖海域”**：是否包括内水、领海、毗连区、专属经济区及大陆架。
2. **“具体办法”**：与税收征收管理法及海洋环境保护法相关规定的衔接。

## 范围与验证

- 模型证明的是第22条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxMarineEngineering`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxMarineEngineering.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

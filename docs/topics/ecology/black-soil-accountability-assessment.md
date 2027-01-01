# 黑土地保护责任考核：黑土地保护法第26条

[English](../../en/topics/ecology/black-soil-accountability-assessment.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/AccountabilityAssessment.lean) · [映射分片](../../mapping/ecology/black-soil-accountability-assessment.md)

《黑土地保护法》第26条规定国务院对四省区人民政府黑土地保护责任落实情况进行考核，并将黑土地保护纳入耕地保护责任目标。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：考核结果、责任落实及耕地保护责任目标内容的具体认定。

## 模型核到的边界

- **第26条**：国务院对四省区人民政府黑土地保护责任落实情况进行考核 ∧ 将黑土地保护情况纳入耕地保护责任目标。

## 算例与边界

- 两项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“考核”**：考核指标、权重、程序及考核结果运用。
2. **“耕地保护责任目标”**：与省级政府耕地保护责任目标考核办法的衔接。

## 范围与验证

- 模型证明的是第26条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.AccountabilityAssessment`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/AccountabilityAssessment.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

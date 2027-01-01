# 向本级人大或其常委会报告并接受监督：黑土地保护法第28条

[English](../../en/topics/ecology/black-soil-reporting-supervision.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/ReportingAndSupervision.lean) · [映射分片](../../mapping/ecology/black-soil-reporting-supervision.md)

《黑土地保护法》第28条规定县级以上人民政府向本级人民代表大会或其常务委员会报告黑土地保护情况，依法接受监督。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：报告内容、报告形式及监督程序的具体认定。

## 模型核到的边界

- **第28条**：向本级人民代表大会或者其常务委员会报告黑土地保护情况 ∧ 依法接受监督。

## 算例与边界

- 两项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“本级人民代表大会或者其常务委员会”**：向人大全体会议还是常委会报告的选择依据。
2. **“依法接受监督”**：监督形式（听取报告、询问、质询、执法检查）与监督法衔接。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.ReportingAndSupervision`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/ReportingAndSupervision.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

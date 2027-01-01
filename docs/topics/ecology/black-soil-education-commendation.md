# 宣传教育与表彰奖励：黑土地保护法第7条

[English](../../en/topics/ecology/black-soil-education-commendation.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/EducationAndCommendation.lean) · [映射分片](../../mapping/ecology/black-soil-education-commendation.md)

《黑土地保护法》第7条分两款规定各级人民政府加强宣传教育提高意识，以及对突出贡献单位和个人给予表彰奖励。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：宣传教育、意识提高、突出贡献及表彰奖励的具体认定。

## 模型核到的边界

- **第7条第1款**：加强黑土地保护宣传教育 ∧ 提高全社会的黑土地保护意识。
- **第7条第2款**：做出突出贡献时，按国家有关规定给予表彰 ∧ 奖励。

## 算例与边界

- 第1款两项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第2款无突出贡献视为未触发而成立；有突出贡献且表彰奖励均成立时成立；任一后果否定时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **第2款“突出贡献”**：认定主体、标准与程序。
2. **“国家有关规定”**：表彰奖励项目的设立与审批依据。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.EducationAndCommendation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/EducationAndCommendation.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

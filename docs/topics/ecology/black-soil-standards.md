# 黑土地保护标准的制定和完善：黑土地保护法第8条

[English](../../en/topics/ecology/black-soil-standards.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/ProtectionStandards.lean) · [映射分片](../../mapping/ecology/black-soil-standards.md)

《黑土地保护法》第8条规定国务院标准化主管部门和农业农村、自然资源、水行政等主管部门按职责分工制定完善黑土地质量和其他保护标准。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：职责分工、标准内容及制定完善行为的具体认定。

## 模型核到的边界

- **第8条**：按职责分工 ∧ 制定和完善黑土地质量标准 ∧ 制定和完善其他保护标准。

## 算例与边界

- 三项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“按照职责分工”**：标准化主管部门与行业主管部门在标准制定中的主次关系。
2. **“黑土地质量和其他保护标准”**：标准类型（国家标准、行业标准、地方标准）及强制性。

## 范围与验证

- 模型证明的是第8条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.ProtectionStandards`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/ProtectionStandards.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 构成犯罪追究刑事责任：黑土地保护法第36条

[English](../../en/topics/ecology/black-soil-criminal-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/CriminalLiability.lean) · [映射分片](../../mapping/ecology/black-soil-criminal-liability.md)

《黑土地保护法》第36条规定违反本法规定构成犯罪的，依法追究刑事责任。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：违反本法、犯罪构成及刑事责任的具体认定。

## 模型核到的边界

- **第36条**：违反本法规定 ∧ 构成犯罪时，依法追究刑事责任。

## 算例与边界

- 任一前提不成立视为未触发而成立；两前提成立且追究刑事责任时成立；两前提成立而未追究时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“构成犯罪的”**：与刑法第338条污染环境罪、第342条非法占用农用地罪等衔接。
2. **行刑衔接**：行政执法机关移送涉嫌犯罪案件的标准与程序。

## 范围与验证

- 模型证明的是第36条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.CriminalLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/CriminalLiability.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

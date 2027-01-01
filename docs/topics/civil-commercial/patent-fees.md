# 申请专利及办理其他手续的缴费义务：专利法第81条

[English](../../en/topics/civil-commercial/patent-fees.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentFees.lean) · [映射分片](../../mapping/civil-commercial/patent-fees.md)

《专利法》第81条规定向国务院专利行政部门申请专利和办理其他手续，应当按照规定缴纳费用。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `Patent*` 各模块不重复。
- 未纳入：申请、手续及费用数额的具体认定。

## 模型核到的边界

- **第81条**：向国务院专利行政部门申请专利和办理其他手续时，须按照规定缴纳费用。

## 算例与边界

- 未申请或未办理手续视为未触发而成立；申请或办理且缴费成立时成立；未缴费时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“规定”**：费用标准由国务院价格主管部门、财政部门会同专利行政部门制定，具体收费项目由法规规章确定。
2. **未缴费法律后果**：视为撤回、终止或不予受理等效果依实施细则另核。

## 范围与验证

- 模型证明的是第81条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFees`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentFees.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

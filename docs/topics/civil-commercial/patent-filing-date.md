# 申请日的确定：专利法第28条

[English](../../en/topics/civil-commercial/patent-filing-date.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentFilingDate.lean) · [映射分片](../../mapping/civil-commercial/patent-filing-date.md)

《专利法》第28条规定申请日为国务院专利行政部门收到申请文件之日，邮寄的以寄出邮戳日为申请日。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `Patent*` 各模块不重复。
- 未纳入：收到日、邮寄及邮戳日期的具体认定。

## 模型核到的边界

- **第28条**：收到申请文件之日为申请日 ∧ 邮寄的以寄出邮戳日为申请日。

## 算例与边界

- 两项均成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **邮戳日期不清或无邮戳**：是否以收到日或其他证明日期为申请日（专利法实施细则另核）。
2. **电子申请**：申请日是否以进入专利局电子系统之日确定。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFilingDate`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentFilingDate.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

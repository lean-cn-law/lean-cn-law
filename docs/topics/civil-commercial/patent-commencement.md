# 施行日期：专利法第82条

[English](../../en/topics/civil-commercial/patent-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentCommencement.lean) · [映射分片](../../mapping/civil-commercial/patent-commencement.md)

《专利法》第82条规定本法自1985年4月1日起施行。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行文本，保留原施行日期条款）。
- 与既有 `Patent*` 各模块不重复。
- 未纳入：施行日期与施行事实的个案适用及2020年修正版（2021-06-01施行）过渡问题。

## 模型核到的边界

- **第82条**：合法公历日期达到1985-04-01（含当日）为施行，之前为未施行；非法公历日期失败关闭为未定。

## 算例与边界

- 1985-03-31、1984-12-31 为未施行；1985-04-01、1985-04-02、1985-12-31、1990-01-01、2020-10-17、2020-10-18、2021-06-01 为施行；1985-13-01、1985-02-29 为非法日期未定。

## 待法学复核的问题

1. **“自1985年4月1日起施行”**：是否包括当日。
2. **2020-10-17 修正自 2021-06-01 施行**：与原施行日期条款及旧申请过渡适用关系。

## 范围与验证

- 模型证明的是第82条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentCommencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentCommencement.lean --check-downstream`：生成 9 个候选（9 有效、0 无效），拦截 9/9，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

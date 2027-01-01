# 施行日期：环境保护税法第29条

[English](../../en/topics/economic/environmental-tax-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxCommencement.lean) · [映射分片](../../mapping/economic/environmental-tax-commencement.md)

《环境保护税法》第29条规定本法自2018年1月1日起施行。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本，保留原施行日期条款）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：施行日期与施行事实的个案适用及2025-10-28修正版过渡问题。

## 模型核到的边界

- **第29条**：合法公历日期达到2018-01-01（含当日）为施行，之前为未施行；非法公历日期失败关闭为未定。

## 算例与边界

- 2017-12-31、2017-06-01 为未施行；2018-01-01、2018-01-02、2018-12-31、2025-10-27、2025-10-28、2019-01-01 为施行；2018-13-01、2017-02-29 为非法日期未定。

## 待法学复核的问题

1. **“自2018年1月1日起施行”**：是否包括当日。
2. **2025-10-28 第二次修正施行**：与原施行日期条款的关系及旧事项适用。

## 范围与验证

- 模型证明的是第29条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCommencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxCommencement.lean --check-downstream`：生成 8 个候选（8 有效、0 无效），拦截 8/8，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

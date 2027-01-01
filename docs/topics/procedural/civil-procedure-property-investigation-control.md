# 查询财产与扣押、冻结、划拨、变价：民事诉讼法第253条

[English](../../en/topics/procedural/civil-procedure-property-investigation-control.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CivilProcedurePart1/PropertyInvestigationAndControl.lean) · [映射分片](../../mapping/procedural/civil-procedure-property-investigation-control.md)

《民事诉讼法》第253条规定：被执行人未按执行通知履行法律文书确定的义务，人民法院有权向有关单位查询被执行人的存款、债券、股票、基金份额等财产情况。人民法院有权根据不同情形扣押、冻结、划拨、变价被执行人的财产。人民法院查询、扣押、冻结、划拨、变价的财产不得超出被执行人应当履行义务的范围。人民法院决定扣押、冻结、划拨、变价财产，应当作出裁定，并发出协助执行通知书，有关单位必须办理。

## 法源与范围

- 《中华人民共和国民事诉讼法》（cn_09_003，2023 年修正，2024-01-01 施行）。
- 与既有 `CivilProcedurePart2` 模块不重复。
- 未纳入：履行通知、财产查询与控制措施、范围限度及裁定、协助执行程序的具体认定。

## 模型核到的边界

- **第253条第1款**：未按执行通知履行义务 ∧ 法院查询财产 ∧ 根据不同情形扣押冻结划拨变价 ∧ 不超出应履行义务范围。
- **第253条第2款**：法院决定财产措施 ∧ 作出裁定 ∧ 发出协助执行通知书 ∧ 有关单位必须办理。

## 算例与边界

- 两款分别为四要件合取。

## 待法学复核的问题

1. **“超出应当履行义务的范围”**：财产价值与生活必需财产界限。
2. **“有关单位必须办理”**：协助义务与责任。

## 范围与验证

- 模型证明的是第253条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CivilProcedurePart1.PropertyInvestigationAndControl`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CivilProcedurePart1.PropertyInvestigationAndControl.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

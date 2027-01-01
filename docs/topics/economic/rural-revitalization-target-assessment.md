# 目标责任制与考核评价制度：乡村振兴促进法第68条

[English](../../en/topics/economic/rural-revitalization-target-assessment.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/TargetAssessment.lean) · [映射分片](../../mapping/economic/rural-revitalization-target-assessment.md)

《乡村振兴促进法》第68条规定国家实行乡村振兴战略实施目标责任制和考核评价制度，并明确上级政府对下级政府考核及结果运用。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：目标责任制具体指标、考核程序及“目标完成情况等”的认定。

## 模型核到的边界

- **第68条（制度）**：实行目标责任制 ∧ 实行考核评价制度。
- **第68条（考核）**：上级人民政府对下级人民政府实施乡村振兴战略的目标完成情况等进行考核 ∧ 考核结果作为地方人民政府及其负责人综合考核评价的重要内容。

## 算例与边界

- 制度模型两项全成立时成立；任一项否定时否定；任一项未定时未定。
- 考核模型两项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“目标完成情况等”**：除目标完成情况外是否包含其他考核事项。
2. **“重要内容”**：考核结果在综合考核评价中的权重或法律效果。

## 范围与验证

- 模型证明的是第68条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.TargetAssessment`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/TargetAssessment.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

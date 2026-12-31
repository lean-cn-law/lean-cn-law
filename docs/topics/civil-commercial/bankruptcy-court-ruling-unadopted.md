# 债权人会议未通过事项的法院裁定：企业破产法第65条

[English](../../en/topics/civil-commercial/bankruptcy-court-ruling-unadopted.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/CourtRulingOnUnadoptedMatters.lean) · [映射分片](../../mapping/civil-commercial/bankruptcy-court-ruling-unadopted.md)

《企业破产法》第65条规定：本法第六十一条第一款第八项、第九项所列事项，经债权人会议表决未通过的，由人民法院裁定。本法第六十一条第一款第十项所列事项，经债权人会议二次表决仍未通过的，由人民法院裁定。对前两款规定的裁定，人民法院可以在债权人会议上宣布或者另行通知债权人。

## 法源与范围

- 《中华人民共和国企业破产法》（cn_03_020，2006-08-27 通过，2007-06-01 施行）。
- 与既有 `Bankruptcy` 模块不重复。
- 未纳入：相关事项范围、未通过/二次未通过、法院裁定及宣布或通知方式的具体认定。

## 模型核到的边界

- **第65条第1款**：第61条第1款第八、九项事项表决未通过 ∧ 由人民法院裁定。
- **第65条第2款**：第61条第1款第十项事项二次表决仍未通过 ∧ 由人民法院裁定。
- **第65条第3款**：前两款裁定 ∧ 法院在债权人会议上宣布或者另行通知债权人。

## 算例与边界

- 三款分别建模，均为两要件合取。

## 待法学复核的问题

1. **“本法第六十一条第一款”事项**：第八、九、十项范围。
2. **“另行通知”**：通知方式与期限。

## 范围与验证

- 模型证明的是第65条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.CourtRulingOnUnadoptedMatters`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Bankruptcy/CourtRulingOnUnadoptedMatters.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

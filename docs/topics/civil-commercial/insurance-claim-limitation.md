# 保险金请求的诉讼时效期间：保险法第26条

[English](../../en/topics/civil-commercial/insurance-claim-limitation.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Insurance/ClaimLimitationPeriods.lean) · [映射分片](../../mapping/civil-commercial/insurance-claim-limitation.md)

《保险法》第26条规定人寿保险以外其他保险的二年诉讼时效和人寿保险的五年诉讼时效，均自其知道或者应当知道保险事故发生之日起计算。

## 法源与范围

- 《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）。
- 分款建模，彼此不重复。
- 未纳入：险种、请求主体及知道或者应当知道之日的具体认定；期间以精确整数年数表达。

## 模型核到的边界

- **第26条第1款**：人寿保险以外的其他保险 ∧ 被保险人或者受益人请求 ∧ `yearsSinceKnowingAccident ≤ 2`。
- **第26条第2款**：人寿保险 ∧ 被保险人或者受益人请求给付保险金 ∧ `yearsSinceKnowingAccident ≤ 5`。

## 算例与边界

- 第1款：第2年成立、第3年否定；第2款：第5年成立、第6年否定。
- 险种或请求主体否定时否定；部分未定时未定。

## 待法学复核的问题

1. **“知道或者应当知道保险事故发生之日”**：起算事实的认定与举证。
2. **年数计算**：期间中止、中断及最后一日规则。

## 范围与验证

- 模型证明的是第26条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ClaimLimitationPeriods.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

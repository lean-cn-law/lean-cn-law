# 重复保险的认定与分摊：保险法第56条

[English](../../en/topics/civil-commercial/insurance-double-insurance.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Insurance/DoubleInsurance.lean) · [映射分片](../../mapping/civil-commercial/insurance-law-disjoint.md)

《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）第五十六条规定重复保险的定义（第4款）、各保险人合计赔款上限与按保险金额比例分摊（第2款），以及投保人通知义务（第1款）和超额保费按比例返还（第3款）。已有模型 `CnLaw.Semantics.DoubleInsurance` 覆盖第2、4款；本次 PR 仅将该模型登记至覆盖台账。

## 法源与范围

- 《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）。
- 已有 `DoubleInsurance.lean`（`CnLaw.Semantics.DoubleInsurance`），不修改模型代码。
- 模型覆盖第56条第2款（合计赔款不得超过保险价值、按有效保额比例分摊）与第4款（重复保险定义）。第1款通知义务与第3款超额保费按比例返还另行处理。

## 模型核到的边界

- **第56条第2款**：各保险人赔偿保险金总和不得超过保险价值；无其他约定时按各保险人保险金额与保险金额总和的比例承担，金额以分为单位并保留精确分数分子。
- **第56条第4款**：同一保险标的、同一保险利益、同一保险事故、两个以上保险人及保险金额总和超过保险价值等定义边界。

## 覆盖登记

- 新增覆盖分片 `data/semantic_coverage/insurance-double-insurance.json`，登记定理：
  - `CnLaw.Semantics.DoubleInsurance.insurer_share`：各保险人按有效保额比例分摊的分子与共同分母。
  - `CnLaw.Semantics.DoubleInsurance.statutory_conserves`：法定分摊合计数等于应赔总额且不超过保险价值。
  - `CnLaw.Semantics.DoubleInsurance.definition_boundaries`：重复保险认定边界。
- 登记后《保险法》未登记条文仅余第22—31条（已由开放 PR #5076—#5085 提交）。

## 待法学复核的问题

1. **第56条第1款通知义务与第3款保费返还**：另行建模。
2. **比例分摊的舍入规则**：模型保留精确分数，货币实际支付时的舍入待规范确定。

## 范围与验证

- 本次 PR 仅补登记已有模块定理至覆盖分片，不新增或修改 Lean 模块。
- `python scripts/semantic_coverage.py --uncovered-articles --law-id cn_03_010 --json`：第56条不再列为未登记；未登记仅余第22—31条。
- `python scripts/verify_all.py --stage topic --base origin/main`：通过。
- `python scripts/verify_all.py --stage checks --base origin/main`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：无新增或修改的 Semantics 模块。

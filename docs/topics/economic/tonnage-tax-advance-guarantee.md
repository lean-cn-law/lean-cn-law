# 先行申报担保与担保财产范围：船舶吨税法第13条

[English](../../en/topics/economic/tonnage-tax-advance-guarantee.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/TonnageTax/AdvanceDeclarationAndGuarantee.lean) · [映射分片](../../mapping/economic/tonnage-tax-advance-guarantee.md)

《船舶吨税法》第13条规定：应税船舶到达港口前，经海关核准先行申报并办结出入境手续的，应税船舶负责人应当向海关提供与其依法履行吨税缴纳义务相适应的担保；应税船舶到达港口后，依照本法规定向海关申报纳税。下列财产、权利可以用于担保：（一）人民币、可自由兑换货币；（二）汇票、本票、支票、债券、存单；（三）银行、非银行金融机构的保函；（四）海关依法认可的其他财产、权利。

## 法源与范围

- 《中华人民共和国船舶吨税法》（cn_05_051，2017-12-27 通过，2018-07-01 施行）。
- 与既有 `TonnageTax` 模块不重复。
- 未纳入：先行申报核准、担保充分性、到港申报及各担保财产权利的具体认定。

## 模型核到的边界

- **第13条第1款**：经核准先行申报并办结手续 ∧ 提供相适应担保 ∧ 到港后依法申报纳税。
- **第13条第2款**：属于列举四类财产权利之一。

## 算例与边界

- 第1款三要件合取；第2款四类择一：任一成立即成立，四项均否定才否定，无任一类成立而有未定则未定。

## 待法学复核的问题

1. **“相适应的担保”**：担保金额与形式。
2. **“其他财产、权利”**：海关认可标准。

## 范围与验证

- 模型证明的是第13条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.TonnageTax.AdvanceDeclarationAndGuarantee`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/TonnageTax/AdvanceDeclarationAndGuarantee.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

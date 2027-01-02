# 格式条款的解释规则：保险法第30条

[English](../../en/topics/civil-commercial/insurance-standard-terms-interpretation.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Insurance/StandardTermsInterpretation.lean) · [映射分片](../../mapping/civil-commercial/insurance-standard-terms-interpretation.md)

《保险法》第30条规定采用保险人提供的格式条款订立的保险合同，对合同条款有争议的按通常理解解释；有两种以上解释时，人民法院或者仲裁机构应作出有利于被保险人和受益人的解释。

## 法源与范围

- 《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）。
- 分句建模，共用第30条完整引文。
- 未纳入：各项概念与事实的具体认定。

## 模型核到的边界

- **第30条第一句**：采用格式条款 ∧ 对合同条款有争议 ∧ 按照通常理解解释。
- **第30条第二句**：采用格式条款 ∧ 有两种以上解释 ∧ 人民法院或者仲裁机构作出有利解释。

## 算例与边界

- 各合取要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“通常理解”**：解释方法与行业惯例。
2. **“两种以上解释”**：解释分歧的认定标准。

## 范围与验证

- 模型证明的是第30条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.StandardTermsInterpretation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/StandardTermsInterpretation.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

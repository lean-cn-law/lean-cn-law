# 核定、通知、赔付期限与禁止非法干预：保险法第23条

[English](../../en/topics/civil-commercial/insurance-claim-assessment-payment.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Insurance/ClaimAssessmentAndPayment.lean) · [映射分片](../../mapping/civil-commercial/insurance-claim-assessment-payment.md)

《保险法》第23条规定保险人对索赔请求的及时核定、复杂情形三十日核定、通知核定结果、达成协议后十日赔付及约定期限履行，未及时履行的赔偿责任，以及禁止非法干预和限制取得保险金权利。

## 法源与范围

- 《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）。
- 分三款及分句建模，第1款多个模型共用该款完整引文。
- 未纳入：各项事实与法律概念的具体认定；三十日、十日以精确整数天数表达。

## 模型核到的边界

- **第23条第1款**：及时核定；复杂情形三十日内核定（合同另有约定除外）；通知核定结果；属于保险责任且达成协议后十日内赔付；合同约定期限按约履行。
- **第23条第2款**：未及时履行前款义务且因此致损的赔偿责任。
- **第23条第3款**：不得非法干预保险人履行赔付义务，不得限制取得保险金权利。

## 算例与边界

- 三十日：第30日成立、第31日否定；十日：第10日成立、第11日否定；合同另有约定的复杂情形期限模型否定。
- 禁止性规则：无非法干预且无限制时成立；任一存在时否定。

## 待法学复核的问题

1. **“及时作出核定”**：及时性判断标准。
2. **“达成协议后十日内”**：协议成立时点及起算日。
3. **“非法干预”**：主体范围与行为类型。

## 范围与验证

- 模型证明的是第23条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.ClaimAssessmentAndPayment`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ClaimAssessmentAndPayment.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 电子认证业务规则的制定、公布、备案与内容：电子签名法第19条

[English](../../en/topics/civil-commercial/electronic-signature-business-rules-filing.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/BusinessRulesAndFiling.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-business-rules-filing.md)

《电子签名法》第19条规定电子认证业务规则制定公布备案及三项内容。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：规则制定公布、备案及内容的具体认定；“等事项”不穷尽。

## 模型核到的边界

- **第1款**：制定公布符合国家规定规则 ∧ 向国务院信息产业主管部门备案。
- **第2款**：包括责任范围 ∧ 作业操作规范 ∧ 信息安全保障措施。

## 算例与边界

- 第1款两要件、第2款三要件合取；按三值语义传播。

## 待法学复核的问题

1. **“符合国家有关规定”**：规定范围。
2. **“等事项”**：兜底事项。

## 范围与验证

- 模型证明的是第19条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.BusinessRulesAndFiling`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/BusinessRulesAndFiling.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

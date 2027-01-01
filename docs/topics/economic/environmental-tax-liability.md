# 违反本法的法律责任：环境保护税法第23条

[English](../../en/topics/economic/environmental-tax-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxLiability.lean) · [映射分片](../../mapping/economic/environmental-tax-liability.md)

《环境保护税法》第23条规定纳税人、税务机关、生态环境主管部门及其工作人员违反本法的，依照税收征收管理法、环境保护法和有关法律法规追究法律责任。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：违反本法与否及具体责任承担的认定。

## 模型核到的边界

- **第23条**：违反本法规定的，须依照《税收征收管理法》《环境保护法》和有关法律法规追究法律责任。

## 算例与边界

- 违反不成立时视为未触发而成立；违反而未追究责任时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“违反本法规定”**：责任竞合时《税收征收管理法》与《环境保护法》的适用顺序。
2. **工作人员责任**：与公职人员政务处分法、刑法的衔接。

## 范围与验证

- 模型证明的是第23条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxLiability.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 农业保险体系：乡村振兴促进法第66条

[English](../../en/topics/economic/rural-revitalization-agricultural-insurance.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/AgriculturalInsurance.lean) · [映射分片](../../mapping/economic/rural-revitalization-agricultural-insurance.md)

《乡村振兴促进法》第66条分两款规定国家农业保险体系及县级以上人民政府对农业保险的保费补贴等支持措施。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：各项任务履行情况及“多层次”“适当”“保费补贴等措施”等概念解释。

## 模型核到的边界

- **第66条第1款**：建立健全多层次农业保险体系 ∧ 完善政策性农业保险制度 ∧ 鼓励商业性保险公司开展农业保险业务 ∧ 支持农民和农业经营主体依法开展互助合作保险。
- **第66条第2款**：采取保费补贴等措施 ∧ 支持保险机构适当增加保险品种 ∧ 扩大农业保险覆盖面 ∧ 促进农业保险发展。

## 算例与边界

- 第1款四项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第2款四项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款“多层次农业保险体系”**：政策性、商业性与互助合作保险之间的关系。
2. **第2款“等保费补贴措施”**：是否包括保费代缴、风险补偿等财政工具。
3. **第2款“适当增加保险品种”**：是否需要设定数量或比例标准。

## 范围与验证

- 模型证明的是第66条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalInsurance`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/AgriculturalInsurance.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

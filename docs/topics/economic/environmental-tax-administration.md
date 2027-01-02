# 征收管理体制：环境保护税法第14条

[English](../../en/topics/economic/environmental-tax-administration.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxAdministration.lean) · [映射分片](../../mapping/economic/environmental-tax-administration.md)

《环境保护税法》第14条分三款规定税务机关征收管理、生态环境主管部门监测管理及地方政府建立协作机制、加强征管与保障入库。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：征收管理、监测管理及协作机制的具体认定。

## 模型核到的边界

- **第14条第1款**：税务机关征收管理 ∧ 依照税收征收管理法 ∧ 依照本法。
- **第14条第2款**：生态环境主管部门负责污染物监测管理 ∧ 依照本法和有关环境保护法律法规。
- **第14条第3款**：建立分工协作工作机制 ∧ 加强环境保护税征收管理 ∧ 保障税款及时足额入库。

## 算例与边界

- 各款所列条件全部成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款“有关规定”**：税收征管法与本法规定不一致时的适用顺序。
2. **第3款“及时足额入库”**：判断标准与财政预算管理衔接。

## 范围与验证

- 模型证明的是第14条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxAdministration`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxAdministration.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

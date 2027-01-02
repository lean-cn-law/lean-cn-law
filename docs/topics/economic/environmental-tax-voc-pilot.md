# 挥发性有机物环境保护税试点：环境保护税法第27条

[English](../../en/topics/economic/environmental-tax-voc-pilot.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxVOCPilot.lean) · [映射分片](../../mapping/economic/environmental-tax-voc-pilot.md)

《环境保护税法》第27条分三款规定挥发性有机物环境保护税试点开展与办法制定备案、试点四项任务及五年内报告并提出修法建议。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：挥发性有机物范围、试点开展、报告内容与修法建议的具体认定。

## 模型核到的边界

- **第27条第1款**：国务院开展试点 ∧ 试点实施办法由国务院制定 ∧ 报全国人大常委会备案。
- **第27条第2款**：合理设定征税范围和税额幅度 ∧ 完善监测技术和排放量计算方法 ∧ 加强工作协同 ∧ 加快推进试点。
- **第27条第3款**：自试点实施办法施行之日起年数 ≤ 5 ∧ 向全国人大常委会报告 ∧ 提出修改法律的建议。

## 算例与边界

- 第1款三项全成立时成立；任一项否定时否定。
- 第2款四项全成立时成立；任一项否定时否定。
- 第3款年数 0–5 且报告、建议均成立时成立；年数 6 否定；报告或建议否定时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“施行之日起五年内”**：起算日是否包括施行日，届满日为第五年对应日还是年末。
2. **“试点实施办法”**：与税收征收管理法及国务院规范性文件的关系。

## 范围与验证

- 模型证明的是第27条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVOCPilot`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxVOCPilot.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

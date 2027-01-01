# 组织、强迫、欺骗、教唆、引诱及提供兴奋剂的责任：体育法第118条

[English](../../en/topics/administrative/sports-doping-inducement-treatment.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/DopingInducementTreatment.lean) · [映射分片](../../mapping/administrative/sports-doping-inducement-treatment.md)

《体育法》第118条规定：组织、强迫、欺骗、教唆、引诱运动员在体育运动中使用兴奋剂的，由国务院体育行政部门或者省、自治区、直辖市人民政府体育行政部门没收非法持有的兴奋剂；直接负责的主管人员和其他直接责任人员四年内不得从事体育管理工作和运动员辅助工作；情节严重的，终身不得从事体育管理工作和运动员辅助工作。向运动员提供或者变相提供兴奋剂的，由国务院体育行政部门或者省、自治区、直辖市人民政府体育行政部门没收非法持有的兴奋剂，并处五万元以上五十万元以下的罚款；有违法所得的，没收违法所得；并给予禁止一定年限直至终身从事体育管理工作和运动员辅助工作的处罚。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：行为、没收、禁业期限、违法所得及情节严重的具体认定。

## 模型核到的边界

- **第118条第1款**：组织等引诱使用兴奋剂 ∧ 没收非法兴奋剂 ∧ 直接责任人员四年内禁业 ∧ 情节严重终身禁业。
- **第118条第2款**：提供或变相提供兴奋剂 ∧ 没收非法兴奋剂 ∧ 没收违法所得 ∧ 禁止一定年限直至终身禁业。
- **第118条第2款（罚款）**：并处五万元以上五十万元以下罚款（5000000–50000000 分，含两端）。

## 算例与边界

- 两款主模型分别为四要件合取；罚款按分区间端点检验。

## 待法学复核的问题

1. **“变相提供”**：认定标准。
2. **“禁止一定年限直至终身”**：裁量基准。

## 范围与验证

- 模型证明的是第118条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

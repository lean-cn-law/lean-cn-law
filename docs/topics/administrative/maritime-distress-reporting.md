# 海上险情报告义务：海上交通安全法第72条

[English](../../en/topics/administrative/maritime-distress-reporting.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/MaritimeTraffic/DistressReportingDuties.lean) · [映射分片](../../mapping/administrative/maritime-distress-reporting.md)

《海上交通安全法》第72条规定：船舶、海上设施、航空器及人员在海上遇险的，应当立即报告海上搜救中心，不得瞒报、谎报海上险情。船舶、海上设施、航空器及人员误发遇险报警信号的，除立即向海上搜救中心报告外，还应当采取必要措施消除影响。其他任何单位、个人发现或者获悉海上险情的，应当立即报告海上搜救中心。

## 法源与范围

- 《中华人民共和国海上交通安全法》（cn_04_005，2021-04-29 修订，2021-09-01 施行）。
- 与既有 `MaritimeTraffic` 模块不重复。
- 未纳入：遇险、立即报告、瞒报谎报、误发信号及消除措施的具体认定。

## 模型核到的边界

- **第72条第1款**：海上遇险 ∧ 立即报告海上搜救中心 ∧ 不得瞒报谎报。
- **第72条第2款**：误发遇险报警信号 ∧ 立即报告 ∧ 采取必要措施消除影响。
- **第72条第3款**：其他单位、个人发现或获悉海上险情 ∧ 立即报告海上搜救中心。

## 算例与边界

- 三款分别建模，均为合取要件。

## 待法学复核的问题

1. **“立即”**：报告时限标准。
2. **“消除影响”**：必要措施范围。

## 范围与验证

- 模型证明的是第72条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.DistressReportingDuties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/MaritimeTraffic/DistressReportingDuties.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

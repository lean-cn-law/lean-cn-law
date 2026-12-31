# 服从救助指令与不配合的救助措施：海上交通安全法第77条

[English](../../en/topics/administrative/maritime-rescue-compliance.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/MaritimeTraffic/RescueInstructionCompliance.lean) · [映射分片](../../mapping/administrative/maritime-rescue-compliance.md)

《海上交通安全法》第77条规定：遇险船舶、海上设施、航空器或者遇险人员应当服从海上搜救中心和现场指挥的指令，及时接受救助。遇险船舶、海上设施、航空器不配合救助的，现场指挥根据险情危急情况，可以采取相应救助措施。

## 法源与范围

- 《中华人民共和国海上交通安全法》（cn_04_005，2021-04-29 修订，2021-09-01 施行）。
- 与既有 `MaritimeTraffic` 模块不重复。
- 未纳入：遇险对象、指令服从、及时接受救助、不配合及现场指挥救助措施的具体认定。

## 模型核到的边界

- **第77条第1款**：遇险对象 ∧ 服从海上搜救中心和现场指挥指令 ∧ 及时接受救助。
- **第77条第2款**：遇险对象不配合救助 ∧ 现场指挥 ∧ 险情危急情况 ∧ 采取相应救助措施。

## 算例与边界

- 两款分别建模，均为合取要件；“可以采取”作为裁量措施入参。

## 待法学复核的问题

1. **“根据险情危急情况”**：危急程度判断标准。
2. **“相应救助措施”**：措施范围与限制。

## 范围与验证

- 模型证明的是第77条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.RescueInstructionCompliance`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/MaritimeTraffic/RescueInstructionCompliance.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

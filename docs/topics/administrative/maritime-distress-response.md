# 遇险应变与弃船义务：海上交通安全法第74条

[English](../../en/topics/administrative/maritime-distress-response.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/MaritimeTraffic/DistressResponseDuties.lean) · [映射分片](../../mapping/administrative/maritime-distress-response.md)

《海上交通安全法》第74条规定：遇险的船舶、海上设施及其所有人、经营人或者管理人应当采取有效措施防止、减少生命财产损失和海洋环境污染。船舶遇险时，乘客应当服从船长指挥，配合采取相关应急措施。乘客有权获知必要的险情信息。船长决定弃船时，应当组织乘客、船员依次离船，并尽力抢救法定航行资料。船长应当最后离船。

## 法源与范围

- 《中华人民共和国海上交通安全法》（cn_04_005，2021-04-29 修订，2021-09-01 施行）。
- 与既有 `MaritimeTraffic` 模块不重复。
- 未纳入：遇险、义务主体、有效措施、乘客配合与知情权、弃船组织与船长最后离船的具体认定。

## 模型核到的边界

- **第74条第1款**：遇险 ∧ 所有人经营人或管理人 ∧ 采取有效措施防止减少损失和污染。
- **第74条第2款**：船舶遇险 ∧ 乘客服从指挥配合应急 ∧ 乘客有权获知必要险情信息。
- **第74条第3款**：船长决定弃船 ∧ 组织乘客船员依次离船 ∧ 尽力抢救法定航行资料 ∧ 船长最后离船。

## 算例与边界

- 三款分别建模，均为合取要件。

## 待法学复核的问题

1. **“有效措施”**：措施适当性标准。
2. **“法定航行资料”**：资料范围。

## 范围与验证

- 模型证明的是第74条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/MaritimeTraffic/DistressResponseDuties.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

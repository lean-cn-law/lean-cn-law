# 托运人的货物处置权：民用航空法第123条

[English](../../en/topics/economic/civil-aviation-consignor-disposal-rights.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/CivilAviation/ConsignorDisposalRights.lean) · [映射分片](../../mapping/economic/civil-aviation-consignor-disposal-rights.md)

《民用航空法》第123条规定托运人在履行合同义务条件下享有货物处置权及其但书，承运人对不能执行的指示负立即通知义务、按指示处理货物致损的责任及追偿，以及第124条权利开始后托运人权利的终止与恢复。

## 法源与范围

- 《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）。
- 分四款及分句建模，共用同款完整引文的模型已注明。
- 未纳入：各项事实与法律概念的具体认定；第124条具体要件不在本模型。

## 模型核到的边界

- **第123条第1款前段**：履行合同义务 ∧ 行使列举处置权。
- **第123条第1款但书**：未致损 ∧ 偿付费用。
- **第123条第2款**：指示不能执行 ∧ 立即通知。
- **第123条第3款**：按指示处理 ∧ 未要求出示单证 ∧ 合法持有人损失 → 承运人责任；但书追偿不受妨碍。
- **第123条第4款**：收货人权利开始 ∧ 未（拒绝接受 ∨ 无法联系）→ 托运人权利终止。

## 算例与边界

- 各合取模型：全部要件成立时成立；任一否定时否定；其余要件成立而部分未定时未定。
- 第4款：收货人权利开始且无例外时终止；例外任一成立时否定。

## 待法学复核的问题

1. **“指示不能执行”及“立即通知”**：判断标准与期间。
2. **“合法持有人”及追偿**：赔偿范围与追偿依据。
3. **第124条权利开始**：与交货条件的衔接。

## 范围与验证

- 模型证明的是第123条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.CivilAviation.ConsignorDisposalRights`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/ConsignorDisposalRights.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

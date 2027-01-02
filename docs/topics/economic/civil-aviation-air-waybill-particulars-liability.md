# 航空货运单说明和声明的正确性责任：民用航空法第121条

[English](../../en/topics/economic/civil-aviation-air-waybill-particulars-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/CivilAviation/AirWaybillParticularsLiability.lean) · [映射分片](../../mapping/economic/civil-aviation-air-waybill-particulars-liability.md)

《民用航空法》第121条规定托运人对航空货运单上关于货物的说明和声明的正确性负责，并分别规定托运人及承运人因说明和声明瑕疵致损的赔偿责任。

## 法源与范围

- 《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）。
- 分三款建模，彼此不重复。
- 未纳入：说明和声明的符合性、正确性、完整性，损失与因果关系及第三人的具体认定。

## 模型核到的边界

- **第121条第1款**：托运人对航空货运单上关于货物的说明和声明的正确性负责。
- **第121条第2款**：说明和声明不符合规定、不正确或者不完全 ∧ 给承运人或者承运人对之负责的其他人造成损失。
- **第121条第3款**：承运人填写的说明和声明不符合规定、不正确或者不完全 ∧ 给托运人或者托运人对之负责的其他人造成损失。

## 算例与边界

- 第1款单一要件：成立 / 否定 / 未定。
- 第2、3款两要件全部成立时成立；任一要件否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“承运人对之负责的其他人”**：范围认定。
2. **损失与因果关系**：举证责任与赔偿范围。

## 范围与验证

- 模型证明的是第121条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillParticularsLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillParticularsLiability.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

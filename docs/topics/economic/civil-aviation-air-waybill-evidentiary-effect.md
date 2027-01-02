# 航空货运单的初步证据效力：民用航空法第122条

[English](../../en/topics/economic/civil-aviation-air-waybill-evidentiary-effect.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/CivilAviation/AirWaybillEvidentiaryEffect.lean) · [映射分片](../../mapping/economic/civil-aviation-air-waybill-evidentiary-effect.md)

《民用航空法》第122条规定航空货运单是合同订立、运输条件及承运人接受货物的初步证据，并区分重量、尺寸、包装及件数说明与数量、体积和情况说明的证明效力。

## 法源与范围

- 《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）。
- 第1款独立建模，第2款两句分别建模并共用完整体文。
- 未纳入：初步证据、当面查对、注明或书写外表情况说明及有利或不利于承运人的具体认定。

## 模型核到的边界

- **第122条第1款**：航空货运单是航空货物运输合同订立和运输条件以及承运人接受货物的初步证据。
- **第122条第2款第一句**：关于重量、尺寸、包装和包装件数的说明具有初步证据的效力。
- **第122条第2款第二句**：数量、体积和情况说明存在 ∧ 未（当面查对 ∧ 注明或书写外表情况说明）→ 不能构成不利于承运人的证据。

## 算例与边界

- 第1款、第2款第一句为单一要件：成立 / 否定 / 未定。
- 第2款第二句：未见面查对或未注明/书写外表说明时成立；当面查对且注明/书写外表说明时否定。

## 待法学复核的问题

1. **“初步证据”**：与举证责任分配的衔接。
2. **“当面查对”及“外表情况的说明”**：形式与记载要求。

## 范围与验证

- 模型证明的是第122条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillEvidentiaryEffect`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillEvidentiaryEffect.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

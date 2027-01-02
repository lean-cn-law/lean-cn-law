# 航空货运单的填写：民用航空法第119条

[English](../../en/topics/economic/civil-aviation-air-waybill-filling.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/CivilAviation/AirWaybillFilling.lean) · [映射分片](../../mapping/economic/civil-aviation-air-waybill-filling.md)

《民用航空法》第119条规定：托运人应当填写航空货运单，连同货物交给承运人；承运人根据托运人的请求填写航空货运单的，在没有相反证据的情况下，应当视为代托运人填写。

## 法源与范围

- 《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）。
- 分两款建模，彼此不重复。
- 未纳入：填写航空货运单、交付承运人、根据托运人请求填写及没有相反证据的具体认定。

## 模型核到的边界

- **第119条第1款**：托运人填写航空货运单 ∧ 连同货物交给承运人。
- **第119条第2款**：承运人根据托运人的请求填写航空货运单 ∧ 没有相反证据 → 视为代托运人填写。

## 算例与边界

- 第1款两要件全部成立时成立；任一要件否定时否定；其余要件成立而部分未定时未定。
- 第2款两要件全部成立时成立；任一要件否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“视为代托运人填写”**：视为的法律效果及可推翻性。
2. **“相反证据”**：证据种类与证明标准。

## 范围与验证

- 模型证明的是第119条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillFilling`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillFilling.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

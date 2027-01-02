# 航空货运单的出具与效力：民用航空法第118条

[English](../../en/topics/economic/civil-aviation-air-waybill-efficacy.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/CivilAviation/AirWaybillEfficacy.lean) · [映射分片](../../mapping/economic/civil-aviation-air-waybill-efficacy.md)

《民用航空法》第118条规定：货物运输应当出具航空货运单，并经双方签名、盖章后生效；托运人未能出示航空货运单、航空货运单不符合规定或者遗失，不影响运输合同的存在或者有效。

## 法源与范围

- 《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）。
- 分两款建模，彼此不重复。
- 未纳入：货物运输、单证出具与签章、三种情形及运输合同存在或者有效的具体认定；第2款不判断其他合同效力规则。

## 模型核到的边界

- **第118条第1款**：货物运输 ∧ 出具航空货运单 ∧ 经双方签名、盖章。
- **第118条第2款**：未能出示、不符合规定或者遗失不影响运输合同的存在或者有效；模型输出运输合同存在或者有效状态本身，与三种情形独立。

## 算例与边界

- 第1款三要件全部成立时成立；任一要件否定时否定；其余要件成立而部分未定时未定。
- 第2款按运输合同存在或者有效状态输出：合同成立时成立，合同否定时否定，合同未定时未定；三种情形的成立、否定或未定均不改变该输出。

## 待法学复核的问题

1. **“不影响运输合同的存在或者有效”**：与合同效力一般规则的关系。
2. **“经双方签名、盖章”**：签名或盖章的具体形式要求。

## 范围与验证

- 模型证明的是第118条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillEfficacy`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillEfficacy.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

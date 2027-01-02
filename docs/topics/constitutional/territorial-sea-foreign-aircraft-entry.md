# 外国航空器进入领海上空：领海及毗连区法第12条

[English](../../en/topics/constitutional/territorial-sea-foreign-aircraft-entry.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/TerritorialSea/ForeignAircraftEntry.lean) · [映射分片](../../mapping/constitutional/territorial-sea-foreign-aircraft-entry.md)

《领海及毗连区法》第12条规定：外国航空器只有根据该国政府与中华人民共和国政府签订的协定、协议，或者经中华人民共和国政府或者其授权的机关批准或者接受，方可进入中华人民共和国领海上空。

## 法源与范围

- 《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）。
- 与既有 `TerritorialSea` 模块不重复。
- 未纳入：协定、批准与进入的具体认定。

## 模型核到的边界

- **第12条**：外国航空器进入中国领海上空 ∧ （政府间协定 ∨ 经中国政府或授权机关批准/接受）。

## 算例与边界

- 进入事实与条件合取：条件两项择一成立即可；条件两项均否定则否定。

## 待法学复核的问题

1. **“其授权的机关”**：授权范围。
2. **“协定、协议”**：协定形式与效力。

## 范围与验证

- 模型证明的是第12条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ForeignAircraftEntry`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/TerritorialSea/ForeignAircraftEntry.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

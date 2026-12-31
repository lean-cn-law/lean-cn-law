# 向外国国家送达方式：外国国家豁免法第17条

[English](../../en/topics/constitutional/foreign-state-immunity-service-methods.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Immunity/ServiceOfProcessMethods.lean) · [映射分片](../../mapping/constitutional/foreign-state-immunity-service-methods.md)

《外国国家豁免法》第17条规定：中华人民共和国的法院向外国国家送达传票或者其他诉讼文书，应当按照下列方式进行：（一）该外国国家与中华人民共和国缔结或者共同参加的国际条约规定的方式；（二）该外国国家接受且中华人民共和国法律不禁止的其他方式。

## 法源与范围

- 《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）。
- 与既有 `Immunity` 模块不重复。
- 未纳入：各送达方式的具体认定。

## 模型核到的边界

- **第17条**：条约规定方式 ∨ 外国接受且中国法律不禁止的其他方式。

## 算例与边界

- 两项择一成立即成立；两项均否定才否定；有未定则未定。

## 待法学复核的问题

1. **“国际条约规定的方式”**：条约适用与保留。
2. **“外国国家接受”**：接受的证明标准。

## 范围与验证

- 模型证明的是第17条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Immunity/ServiceOfProcessMethods.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

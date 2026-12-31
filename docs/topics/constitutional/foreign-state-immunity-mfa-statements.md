# 外交部证明文件与意见：外国国家豁免法第19条

[English](../../en/topics/constitutional/foreign-state-immunity-mfa-statements.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Immunity/ForeignMinistryStatements.lean) · [映射分片](../../mapping/constitutional/foreign-state-immunity-mfa-statements.md)

《外国国家豁免法》第19条规定：中华人民共和国外交部就以下有关国家行为的事实问题出具的证明文件，中华人民共和国的法院应当采信：（一）案件中的相关国家是否构成本法第二条第一项中的外国主权国家；（二）本法第十七条规定的外交照会是否送达以及何时送达；（三）其他有关国家行为的事实问题。对于前款以外其他涉及外交事务等重大国家利益的问题，中华人民共和国外交部可以向中华人民共和国的法院出具意见。

## 法源与范围

- 《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）。
- 与既有 `Immunity` 模块不重复。
- 未纳入：外交部证明文件、采信义务、重大国家利益问题与意见的具体认定。

## 模型核到的边界

- **第19条第1款**：外交部就列举国家行为事实问题出具证明文件 ∧ 中国法院应当采信。
- **第19条第2款**：前款以外其他涉及外交事务等重大国家利益问题 ∧ 外交部可以向法院出具意见。

## 算例与边界

- 两款分别建模，均为两要件合取。

## 待法学复核的问题

1. **“有关国家行为的事实问题”**：事实与法律判断区分。
2. **“重大国家利益的问题”**：范围与意见效力。

## 范围与验证

- 模型证明的是第19条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Immunity.ForeignMinistryStatements`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Immunity/ForeignMinistryStatements.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

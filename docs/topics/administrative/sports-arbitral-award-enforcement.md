# 体育仲裁裁决的履行与申请执行：体育法第99条

[English](../../en/topics/administrative/sports-arbitral-award-enforcement.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/ArbitralAwardEnforcement.lean) · [映射分片](../../mapping/administrative/sports-arbitral-award-enforcement.md)

《体育法》第99条规定：当事人应当履行体育仲裁裁决。一方当事人不履行的，另一方当事人可以依照《中华人民共和国民事诉讼法》的有关规定向人民法院申请执行。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：裁决履行义务与申请执行权的具体认定。

## 模型核到的边界

- **第99条**：当事人应当履行体育仲裁裁决 ∧ 一方不履行时另一方可以依照民事诉讼法规定向人民法院申请执行。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“依照民事诉讼法申请执行”**：执行程序与审查标准。
2. **“不履行”**：拒绝履行与迟延履行。

## 范围与验证

- 模型证明的是第99条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

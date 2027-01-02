# 体育仲裁庭制：体育法第94条

[English](../../en/topics/administrative/sports-arbitration-tribunal.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/ArbitrationTribunal.lean) · [映射分片](../../mapping/administrative/sports-arbitration-tribunal.md)

《体育法》第94条规定：体育仲裁委员会裁决体育纠纷实行仲裁庭制。仲裁庭组成人数应当是单数，具体组成办法由体育仲裁规则规定。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：仲裁庭制、人数单数与组成办法的具体认定。

## 模型核到的边界

- **第94条**：实行仲裁庭制 ∧ 仲裁庭组成人数为单数 ∧ 具体组成办法由体育仲裁规则规定。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“单数”**：人数构成的刚性要求与独任仲裁庭适用。
2. **“具体组成办法”**：规则授权范围。

## 范围与验证

- 模型证明的是第94条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.ArbitrationTribunal`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ArbitrationTribunal.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

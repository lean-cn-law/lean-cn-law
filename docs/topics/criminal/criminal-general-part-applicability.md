# 总则对其他有刑罚规定的法律的适用：刑法第101条的两档选择

[English](../../en/topics/criminal/criminal-general-part-applicability.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/GeneralPartApplicabilityCrime.lean) · [映射分片](../../mapping/criminal/criminal-general-part-applicability.md)

《刑法》第101条规定：本法总则适用于其他有刑罚规定的法律，但是其他法律有特别规定的除外。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百零一条。
- 与既有总则模块不重复。
- 未纳入：“其他有刑罚规定的法律”“特别规定”的认定，其他法律中刑罚规定的效力与冲突解决。

## 模型核到的边界

- **第101条（总则适用与其他法律特别规定两档）**：其他有刑罚规定的法律 ∧ 无特别规定 → 适用本法总则；其他有刑罚规定的法律 ∧ 有特别规定 → 适用其他法律特别规定；两档互斥。

## 算例与边界

- 两档互斥：其他有刑罚规定的法律且无特别规定 → 第一档成立、第二档否定；有特别规定 → 反之；是否特别规定未定 → 两档均为未定。

## 待法学复核的问题

1. **“其他有刑罚规定的法律”**：范围。
2. **“特别规定”**：含义与认定标准。
3. **单行刑法与附属刑法中的特别规定**：留待法学复核。

## 范围与验证

- 模型证明的是第101条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GeneralPartApplicabilityCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/GeneralPartApplicabilityCrime.lean --check-downstream`：生成 13 个候选（13 有效、0 无效），拦截 13/13，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 立法目的：公证法第1条

[English](../../en/topics/administrative/notarization-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/NotarizationPurpose.lean) · [映射分片](../../mapping/administrative/notarization-purpose.md)

《公证法》第1条规定：为规范公证活动，保障公证机构和公证员依法履行职责，预防纠纷，保障自然人、法人或者其他组织的合法权益，制定本法。

## 法源与范围

- 《中华人民共和国公证法》（cn_04_047，2017-09-01 修正，2018-01-01 施行）。
- 与既有 `LawyersAndNotarization` / `Notarization` 模块不重复。
- 未纳入：四项目的的具体认定。

## 模型核到的边界

- **第1条**：规范公证活动 ∧ 保障公证机构和公证员依法履行职责 ∧ 预防纠纷 ∧ 保障自然人、法人或者其他组织合法权益。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“预防纠纷”**：公证的预防性功能边界。
2. **“合法权益”**：保障对象范围。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose.lean --check-downstream`：生成 13 个候选（13 有效、0 无效），拦截 13/13，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

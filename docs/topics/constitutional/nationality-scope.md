# 适用范围：国籍法第1条

[English](../../en/topics/constitutional/nationality-scope.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityScope.lean) · [映射分片](../../mapping/constitutional/nationality-scope.md)

《国籍法》第1条规定：中华人民共和国国籍的取得、丧失和恢复，都适用本法。

## 法源与范围

- 《中华人民共和国国籍法》（cn_02_005，1980-09-10 公布施行）。
- 与既有 `Nationality` 模块不重复。
- 未纳入：国籍取得、丧失与恢复的具体认定。

## 模型核到的边界

- **第1条**：国籍取得适用本法 ∧ 丧失适用本法 ∧ 恢复适用本法。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“取得、丧失和恢复”**：与特别行政区护照等相关规范衔接。
2. **“都适用本法”**：是否存在国际条约例外。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityScope`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/PublicOffice/NationalityScope.lean --check-downstream`：生成 9 个候选（9 有效、0 无效），拦截 9/9，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

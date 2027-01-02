# 中国公民退出中国国籍的条件：国籍法第10条

[English](../../en/topics/constitutional/nationality-renunciation-conditions.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityRenunciationConditions.lean) · [映射分片](../../mapping/constitutional/nationality-renunciation-conditions.md)

《国籍法》第10条规定：中国公民具有下列条件之一的，可以经申请批准退出中国国籍：一、外国人的近亲属；二、定居在外国的；三、有其它正当理由。

## 法源与范围

- 《中华人民共和国国籍法》（cn_02_005，1980-09-10 公布施行）。
- 与既有 `Nationality` 模块不重复。
- 未纳入：中国公民身份、亲属/定居等三条件与批准的具体认定。

## 模型核到的边界

- **第10条**：中国公民 ∧ 三条件之一 ∧ 经申请批准退出中国国籍。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“其它正当理由”**：兜底范围。
2. **“定居在外国的”**：定居认定标准。

## 范围与验证

- 模型证明的是第10条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationConditions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/PublicOffice/NationalityRenunciationConditions.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

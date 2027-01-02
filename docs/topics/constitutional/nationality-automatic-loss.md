# 自愿取得外国国籍自动丧失中国国籍：国籍法第9条

[English](../../en/topics/constitutional/nationality-automatic-loss.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityAutomaticLoss.lean) · [映射分片](../../mapping/constitutional/nationality-automatic-loss.md)

《国籍法》第9条规定：定居外国的中国公民，自愿加入或取得外国国籍的，即自动丧失中国国籍。

## 法源与范围

- 《中华人民共和国国籍法》（cn_02_005，1980-09-10 公布施行）。
- 与既有 `Nationality` 模块不重复。
- 未纳入：定居外国、自愿取得外国国籍与自动丧失的具体认定。

## 模型核到的边界

- **第9条**：定居外国的中国公民 ∧ 自愿加入或取得外国国籍 ∧ 自动丧失中国国籍。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“定居外国”**：定居认定标准。
2. **“自愿”**：被动取得外国国籍情形。

## 范围与验证

- 模型证明的是第9条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityAutomaticLoss`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/PublicOffice/NationalityAutomaticLoss.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

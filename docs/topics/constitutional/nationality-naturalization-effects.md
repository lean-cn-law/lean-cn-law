# 加入中国国籍的效力：国籍法第8条

[English](../../en/topics/constitutional/nationality-naturalization-effects.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityNaturalizationEffects.lean) · [映射分片](../../mapping/constitutional/nationality-naturalization-effects.md)

《国籍法》第8条规定：申请加入中国国籍获得批准的，即取得中国国籍；被批准加入中国国籍的，不得再保留外国国籍。

## 法源与范围

- 《中华人民共和国国籍法》（cn_02_005，1980-09-10 公布施行）。
- 与既有 `Nationality` 模块不重复。
- 未纳入：取得国籍与不得保留外国国籍的具体认定。

## 模型核到的边界

- **第8条**：申请获批即取得中国国籍 ∧ 被批准加入不得再保留外国国籍。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“不得再保留外国国籍”**：放弃外国国籍证明与过渡。
2. **“即取得”**：生效时点。

## 范围与验证

- 模型证明的是第8条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationEffects`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/PublicOffice/NationalityNaturalizationEffects.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

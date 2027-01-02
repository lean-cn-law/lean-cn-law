# 退出中国国籍的效力：国籍法第11条

[English](../../en/topics/constitutional/nationality-renunciation-effect.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityRenunciationEffect.lean) · [映射分片](../../mapping/constitutional/nationality-renunciation-effect.md)

《国籍法》第11条规定：申请退出中国国籍获得批准的，即丧失中国国籍。

## 法源与范围

- 《中华人民共和国国籍法》（cn_02_005，1980-09-10 公布施行）。
- 与既有 `Nationality` 模块不重复。
- 未纳入：退出批准与即丧失中国国籍的具体认定。

## 模型核到的边界

- **第11条**：申请退出中国国籍获批 ∧ 即丧失中国国籍。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“即丧失”**：生效时点与证明义务。
2. **“获得批准”**：不予批准救济。

## 范围与验证

- 模型证明的是第11条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationEffect`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/PublicOffice/NationalityRenunciationEffect.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

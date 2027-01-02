# 不承认双重国籍：国籍法第3条

[English](../../en/topics/constitutional/nationality-no-dual-nationality.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityNoDualNationality.lean) · [映射分片](../../mapping/constitutional/nationality-no-dual-nationality.md)

《国籍法》第3条规定：中华人民共和国不承认中国公民具有双重国籍。

## 法源与范围

- 《中华人民共和国国籍法》（cn_02_005，1980-09-10 公布施行）。
- 与既有 `Nationality` 模块不重复。
- 未纳入：中国公民身份与双重国籍认定的具体认定。

## 模型核到的边界

- **第3条**：中国公民 ∧ 中华人民共和国不承认中国公民具有双重国籍。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“不承认”**：双重国籍状态的认定与处理。
2. **“中国公民”**：涉及港澳居民的情形。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityNoDualNationality`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/PublicOffice/NationalityNoDualNationality.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

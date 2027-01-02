# 施行日期与公布：国籍法第18条

[English](../../en/topics/constitutional/nationality-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityCommencement.lean) · [映射分片](../../mapping/constitutional/nationality-commencement.md)

《国籍法》第18条规定：本法自公布之日起施行。

## 法源与范围

- 《中华人民共和国国籍法》（cn_02_005，1980-09-10 公布施行）。
- 与既有 `Nationality` 模块不重复。
- 未纳入：公布日期与施行日期认定的具体认定。

## 模型核到的边界

- **第18条**：本法自公布之日起施行。

## 算例与边界

- 单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“公布之日”**：公布方式与日期认定。
2. **施行衔接**：与旧国籍规范衔接。

## 范围与验证

- 模型证明的是第18条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityCommencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/PublicOffice/NationalityCommencement.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 公共健康目的下的药品强制许可与出口：专利法第55条

[English](../../en/topics/civil-commercial/patent-public-health-compulsory-license.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentPublicHealthCompulsoryLicense.lean) · [映射分片](../../mapping/civil-commercial/patent-public-health-compulsory-license.md)

《专利法》第55条规定为公共健康目的对取得专利权的药品，国务院专利行政部门可以给予制造并出口到符合国际条约规定国家或地区的强制许可。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `PatentCompulsoryLicense` 等模块不重复。
- 未纳入：公共健康目的、专利药品及符合国际条约国家或地区的具体认定。

## 模型核到的边界

- **第55条**：为公共健康目的 ∧ 针对取得专利权的药品时，可以给予制造并出口至符合国际条约规定国家或地区的强制许可。

## 算例与边界

- 前提不成立视为未触发而成立；前提成立且给予强制许可时成立；前提成立而未给予时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“公共健康目的”**：与《TRIPS协定》及《多哈宣言》第6段机制、修正案议定书的衔接。
2. **“符合中华人民共和国参加的有关国际条约规定的国家或者地区”**：国家/地区清单的确定与更新。

## 范围与验证

- 模型证明的是第55条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicHealthCompulsoryLicense`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentPublicHealthCompulsoryLicense.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

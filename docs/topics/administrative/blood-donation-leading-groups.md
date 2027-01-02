# 鼓励国家工作人员、现役军人和高等学校在校学生率先献血：献血法第7条

[English](../../en/topics/administrative/blood-donation-leading-groups.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/BloodDonation/LeadingGroups.lean) · [映射分片](../../mapping/administrative/blood-donation-leading-groups.md)

《献血法》第7条规定国家鼓励国家工作人员、现役军人和高等学校在校学生率先献血，为树立社会新风尚作表率。

## 法源与范围

- 《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）。
- 与既有 `BloodDonation` 模块不重复。
- 未纳入：鼓励举措、三类主体身份及表率作用的具体认定。

## 模型核到的边界

- **第7条**：国家鼓励国家工作人员、现役军人和高等学校在校学生率先献血 ∧ 为树立社会新风尚作表率。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“率先献血”**：鼓励性规范的实现方式。
2. **“高等学校在校学生”**：范围界定。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.BloodDonation.LeadingGroups`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/LeadingGroups.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

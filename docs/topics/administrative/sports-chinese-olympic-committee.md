# 中国奥林匹克委员会：体育法第63条

[English](../../en/topics/administrative/sports-chinese-olympic-committee.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/ChineseOlympicCommittee.lean) · [映射分片](../../mapping/administrative/sports-chinese-olympic-committee.md)

《体育法》第63条规定：中国奥林匹克委员会是以发展体育和推动奥林匹克运动为主要任务的体育组织，代表中国参与国际奥林匹克事务。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：组织主要任务与代表参与国际奥林匹克事务的具体认定。

## 模型核到的边界

- **第63条**：以发展体育和推动奥林匹克运动为主要任务的体育组织 ∧ 代表中国参与国际奥林匹克事务。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“代表中国参与国际奥林匹克事务”**：代表资格与授权。
2. **“推动奥林匹克运动”**：主要任务边界。

## 范围与验证

- 模型证明的是第63条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

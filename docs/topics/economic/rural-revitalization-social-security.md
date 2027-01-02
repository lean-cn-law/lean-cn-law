# 统筹社会保障与社会救助：乡村振兴促进法第54条

[English](../../en/topics/economic/rural-revitalization-social-security.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/SocialSecurity.lean) · [映射分片](../../mapping/economic/rural-revitalization-social-security.md)

《乡村振兴促进法》第54条分三款规定城乡统筹社会保障、农民参保支持及社会救助与关爱服务。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：各项任务履行情况与“按照规定”“具备条件”“等社会救助”的认定。

## 模型核到的边界

- **第54条第1款**：完善城乡统筹社会保障制度 ∧ 健全保障机制 ∧ 支持乡村提高管理服务水平 ∧ 健全基本养老保险待遇确定和调整机制 ∧ 确保待遇逐步提高。
- **第54条第2款**：支持农民参加城乡居民基本养老保险、基本医疗保险 ∧ 鼓励符合条件人员参加职工社会保险。
- **第54条第3款**：推进城乡最低生活保障制度统筹发展 ∧ 提高农村特困人员供养等社会救助水平 ∧ 加强特定群体关爱服务 ∧ 支持发展农村普惠型和互助性养老。

## 算例与边界

- 第1款五项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第2款两项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第3款四项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款“逐步提高”**：是否作为持续性义务而非时点义务。
2. **第2款“鼓励具备条件”**：鼓励性规范的法律效力及“具备条件”的认定标准。
3. **第3款“等社会救助”“普惠型养老服务和互助性养老”**：范围与认定。

## 范围与验证

- 模型证明的是第54条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.SocialSecurity`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/SocialSecurity.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

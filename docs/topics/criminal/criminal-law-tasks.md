# 刑法的任务（宣示性条款）：刑法第2条

[English](../../en/topics/criminal/criminal-law-tasks.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/CriminalLawTasksCrime.lean) · [映射分片](../../mapping/criminal/criminal-law-tasks.md)

《刑法》第2条规定：中华人民共和国刑法的任务，是用刑罚同一切犯罪行为作斗争，以保卫国家安全，保卫人民民主专政的政权和社会主义制度，保护国有财产和劳动群众集体所有的财产，保护公民私人所有的财产，保护公民的人身权利、民主权利和其他权利，维护社会秩序、经济秩序，保障社会主义建设事业的顺利进行。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二条。
- 与既有模块不重复。
- 未纳入：定罪处刑后果；各项任务目标的解释性认定，第1条立法目的、第3条至第5条基本原则与具体条文。

## 模型核到的边界

- **第2条（刑法任务，宣示性）**：用刑罚同一切犯罪行为作斗争 ∧ 保卫国家安全 ∧ 保卫人民民主专政的政权和社会主义制度 ∧ 保护国有财产和劳动群众集体所有的财产 ∧ 保护公民私人所有的财产 ∧ 保护公民的人身权利、民主权利和其他权利 ∧ 维护社会秩序、经济秩序 ∧ 保障社会主义建设事业的顺利进行 → 第2条刑法任务的范畴要件成立。

## 算例与边界

- 八项合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **宣示性条款是否适合以合取模型核验**：留待法学复核。
2. **各项任务目标**：解释性内容。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CriminalLawTasksCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.CriminalLawTasksCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

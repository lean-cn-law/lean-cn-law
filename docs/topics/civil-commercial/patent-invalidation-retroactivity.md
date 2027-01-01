# 专利权无效宣告的溯及力与返还：专利法第47条

[English](../../en/topics/civil-commercial/patent-invalidation-retroactivity.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentInvalidationRetroactivity.lean) · [映射分片](../../mapping/civil-commercial/patent-invalidation-retroactivity.md)

《专利法》第47条分三款规定无效专利权自始不存在、无效决定无追溯力及恶意赔偿，以及公平原则下返还费用。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `PatentInvalidation`、`PatentInvalidationProcedure` 等模块不重复。
- 未纳入：宣告无效、恶意、损失、公平原则及返还范围的具体认定。

## 模型核到的边界

- **第47条第1款**：专利权被宣告无效时视为自始即不存在。
- **第47条第2款前段**：对已执行判决调解书、已履行处理决定、已履行许可转让合同不具有追溯力。
- **第47条第2款但书**：因专利权人恶意给他人造成损失的，应当给予赔偿。
- **第47条第3款**：不返还赔偿金、使用费、转让费明显违反公平原则的，应当全部或部分返还。

## 算例与边界

- 条件规范各款：条件不成立视为未触发而成立；条件成立且后果成立时成立；条件成立而后果否定时否定；未定按强克莱尼语义传播。
- 第2款前段：三项均不具有追溯力时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第2款“不具有追溯力”**：是否及于未履行的许可合同或正在诉讼中的案件。
2. **第2款但书“恶意”**：主观恶意认定标准及损失举证责任。
3. **第3款“明显违反公平原则”**：判断主体与返还比例确定。

## 范围与验证

- 模型证明的是第47条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentInvalidationRetroactivity`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentInvalidationRetroactivity.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

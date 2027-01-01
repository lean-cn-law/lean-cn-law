# 黑土地生态保护与周边环境修复：黑土地保护法第15条

[English](../../en/topics/ecology/black-soil-ecological-protection.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/EcologicalProtection.lean) · [映射分片](../../mapping/ecology/black-soil-ecological-protection.md)

《黑土地保护法》第15条规定县级以上人民政府加强黑土地生态保护、周边林地草原湿地保护修复、荒山荒坡治理及生态功能提升。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：保护修复、治理、生态功能及自然生态环境的具体认定。

## 模型核到的边界

- **第15条**：生态保护及周边林地草原湿地保护修复 ∧ 荒山荒坡治理 ∧ 提升涵养水源、保持水土、防风固沙、维护生物多样性等生态功能 ∧ 维持有利于黑土地保护的自然生态环境。

## 算例与边界

- 四项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“周边林地、草原、湿地”**：周边范围及与森林法、草原法、湿地保护法衔接。
2. **“等生态功能”**：除列举四项外的其他生态功能认定。

## 范围与验证

- 模型证明的是第15条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.EcologicalProtection`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/EcologicalProtection.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

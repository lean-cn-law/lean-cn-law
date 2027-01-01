# 新型农业补贴政策体系：乡村振兴促进法第60条

[English](../../en/topics/economic/rural-revitalization-agricultural-subsidies.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/AgriculturalSubsidies.lean) · [映射分片](../../mapping/economic/rural-revitalization-agricultural-subsidies.md)

《乡村振兴促进法》第60条规定国家按增加总量、优化存量、提高效能原则构建高质量绿色发展导向的新型农业补贴政策体系。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：三项原则与“高质量绿色发展”“新型农业补贴政策体系”的具体认定。

## 模型核到的边界

- **第60条**：增加总量 ∧ 优化存量 ∧ 提高效能 ∧ 构建高质量绿色发展导向的新型农业补贴政策体系。

## 算例与边界

- 四项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“增加总量、优化存量、提高效能”**：三项是否均为独立原则。
2. **“高质量绿色发展为导向”**：是否作为新型农业补贴政策体系的独立要件。

## 范围与验证

- 模型证明的是第60条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalSubsidies`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/AgriculturalSubsidies.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

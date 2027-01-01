# 黑土地保护政策与目标：黑土地保护法第3条

[English](../../en/topics/ecology/black-soil-policy-objectives.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/PolicyAndObjectives.lean) · [映射分片](../../mapping/ecology/black-soil-policy-objectives.md)

《黑土地保护法》第3条规定国家黑土地保护政策、财政投入、四项综合措施及总量、功能、质量、产能目标。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：政策、投入、措施及目标达成的具体认定。

## 模型核到的边界

- **第3条**：科学有效政策 ∧ 保障财政投入 ∧ 综合采取工程、农艺、农机、生物措施 ∧ 保护优良生产能力 ∧ 总量不减少 ∧ 功能不退化 ∧ 质量有提升 ∧ 产能可持续。

## 算例与边界

- 八项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“科学、有效”**：评价标准与由谁评价。
2. **四项指标（总量、功能、质量、产能）**：监测周期、统计口径与考核衔接。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.PolicyAndObjectives`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/PolicyAndObjectives.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

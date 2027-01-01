# 已满七十五周岁的人的从宽处罚：刑法第17条之一

[English](../../en/topics/criminal/criminal-elderly-leniency.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ElderlyLeniencyCrime.lean) · [映射分片](../../mapping/criminal/criminal-elderly-leniency.md)

《刑法》第17条之一规定：已满七十五周岁的人故意犯罪的，可以从轻或者减轻处罚；过失犯罪的，应当从轻或者减轻处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十七条之一。
- 与既有模块不重复。
- 未纳入：“故意犯罪”“过失犯罪”“从轻或者减轻处罚”的具体裁量。

## 模型核到的边界

- **第17条之一（故意犯罪）**：故意犯罪 ∧ 75 ≤ 年龄 → 可以从轻或者减轻处罚。
- **第17条之一（过失犯罪）**：过失犯罪 ∧ 75 ≤ 年龄 → 应当从轻或者减轻处罚。

## 算例与边界

- 年龄边界：74 周岁否定、75 与 76 周岁成立。

## 待法学复核的问题

1. **“故意犯罪”“过失犯罪”**：认定。
2. **“可以从轻或者减轻处罚”**：裁量标准。
3. **“应当从轻或者减轻处罚”**：从轻与减轻的选择。

## 范围与验证

- 模型证明的是第17条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ElderlyLeniencyCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ElderlyLeniencyCrime.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

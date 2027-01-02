# 前科报告义务：刑法第100条的构成要件与数值阈值

[English](../../en/topics/criminal/criminal-prior-conviction-report.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PriorConvictionReportCrime.lean) · [映射分片](../../mapping/criminal/criminal-prior-conviction-report.md)

《刑法》第100条规定：依法受过刑事处罚的人，在入伍、就业的时候，应当如实向有关单位报告自己曾受过刑事处罚，不得隐瞒。犯罪的时候不满十八周岁被判处五年有期徒刑以下刑罚的人，免除前款规定的报告义务。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百条；辅助法源为第九十九条（以上、以下、以内包括本数）。
- 与既有总则模块不重复。
- 未纳入：“依法受过刑事处罚”“入伍、就业”“如实报告”“不得隐瞒”“有关单位”的认定与违反义务的后果，其他刑种作为“五年有期徒刑以下刑罚”的数值刻画。

## 模型核到的边界

- **第100条第一款（报告义务）**：依法受过刑事处罚 ∧ 在入伍、就业的时候 → 前科报告义务成立。
- **第100条第二款（免除报告义务）**：犯罪的时候不满十八周岁 ∧ 被判处五年有期徒刑以下刑罚 → 免除前款规定的报告义务。
- **第100条第二款年龄阈值**：犯罪时年龄 < 18 周岁；≥ 18 周岁不属于。
- **第100条第二款刑期阈值**：有期徒刑月数 ≤ 60（五年以下，含本数）；> 60 个月不属于。

## 算例与边界

- 义务二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 年龄边界：17 岁成立；18 岁否定。
- 月数边界：59 与 60 个月成立；61 个月否定。

## 待法学复核的问题

1. **“依法受过刑事处罚”**：范围。
2. **“入伍、就业”**：时点与范围。
3. **“五年有期徒刑以下刑罚”**：其他刑种（管制、拘役、罚金等）是否属于或如何并列。
4. **违反报告义务的后果**：不在本模型。

## 范围与验证

- 模型证明的是第100条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PriorConvictionReportCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PriorConvictionReportCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

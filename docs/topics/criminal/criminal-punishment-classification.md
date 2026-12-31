# 刑罚分为主刑和附加刑：刑法第32条的二分

[English](../../en/topics/criminal/criminal-punishment-classification.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PunishmentClassificationCrime.lean) · [映射分片](../../mapping/criminal/criminal-punishment-classification.md)

《刑法》第32条规定：刑罚分为主刑和附加刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十二条。
- 与既有模块不重复。
- 未纳入：“属于主刑”“属于附加刑”的认定（第33条、第34条）。

## 模型核到的边界

- **第32条（刑罚分为主刑和附加刑）**：属于主刑或者属于附加刑 → 第32条刑罚分类成立。

## 算例与边界

- “或者”三值刻画：任一成立 → 成立；二者均否定 → 否定；有未定且无成立 → 未定。

## 待法学复核的问题

1. **“属于主刑”“属于附加刑”**：与第33条、第34条种类列举的衔接。
2. **主刑与附加刑是否穷尽**：第33条、第34条明文列举。

## 范围与验证

- 模型证明的是第32条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PunishmentClassificationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PunishmentClassificationCrime.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

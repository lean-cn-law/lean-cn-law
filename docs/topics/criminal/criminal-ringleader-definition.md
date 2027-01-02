# 首要分子的定义：刑法第97条的二项要件

[English](../../en/topics/criminal/criminal-ringleader-definition.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/RingleaderDefinitionCrime.lean) · [映射分片](../../mapping/criminal/criminal-ringleader-definition.md)

《刑法》第97条规定：本法所称首要分子，是指在犯罪集团或者聚众犯罪中起组织、策划、指挥作用的犯罪分子。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十七条。
- 与既有总则模块不重复。
- 未纳入：“犯罪集团或者聚众犯罪”“起组织、策划、指挥作用”的认定，第26条犯罪集团规定，第97条在各分则条文中的适用。

## 模型核到的边界

- **第97条（首要分子）**：在犯罪集团或者聚众犯罪中 ∧ 起组织、策划、指挥作用的 → 属于首要分子。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。

## 待法学复核的问题

1. **“犯罪集团或者聚众犯罪”**：范围与第26条、第290条等的衔接。
2. **“组织、策划、指挥作用”**：三种作用的认定。
3. **分则各条“首要分子”的适用**：不在本模型。

## 范围与验证

- 模型证明的是第97条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RingleaderDefinitionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RingleaderDefinitionCrime.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

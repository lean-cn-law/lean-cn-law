# 遗物史料收集保护陈列与研究编纂宣传及革命老区资源：英雄烈士保护法第16条

[English](../../en/topics/constitutional/heroes-martyrs-relics-materials-old-areas.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/RelicsHistoricalMaterialsAndOldAreas.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-relics-materials-old-areas.md)

《英雄烈士保护法》第16条规定遗物史料工作及革命老区资源优势。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：遗物史料工作、革命老区资源及研究宣传教育的具体认定。

## 模型核到的边界

- **第1款**：加强收集保护陈列展示 ∧ 组织研究编纂宣传。
- **第2款**：鼓励支持老区发挥资源优势 ∧ 开展研究宣传教育。

## 算例与边界

- 各款两要件合取；按三值语义传播。

## 待法学复核的问题

1. **“革命老区”**：范围界定。
2. **“发挥当地资源优势”**：资源利用方式。

## 范围与验证

- 模型证明的是第16条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.RelicsHistoricalMaterialsAndOldAreas`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/RelicsHistoricalMaterialsAndOldAreas.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

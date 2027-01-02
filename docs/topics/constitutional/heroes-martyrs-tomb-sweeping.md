# 英雄烈士祭扫制度礼仪规范与遗属祭扫便利：英雄烈士保护法第12条

[English](../../en/topics/constitutional/heroes-martyrs-tomb-sweeping.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/TombSweepingSystem.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-tomb-sweeping.md)

《英雄烈士保护法》第12条规定祭扫制度和礼仪规范、引导公民庄严有序祭扫及遗属祭扫便利。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：祭扫制度礼仪、引导祭扫及遗属便利的具体认定。

## 模型核到的边界

- **第1款**：建立健全祭扫制度和礼仪规范 ∧ 引导公民庄严有序祭扫。
- **第2款**：县级以上有关部门为遗属祭扫提供便利。

## 算例与边界

- 第1款两要件合取；第2款单要件；按三值语义传播。

## 待法学复核的问题

1. **“祭扫制度和礼仪规范”**：国家层面制度内容。
2. **“英雄烈士遗属”**：范围界定。

## 范围与验证

- 模型证明的是第12条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.TombSweepingSystem`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/TombSweepingSystem.lean --check-downstream`：生成 8 个候选（8 有效、0 无效），拦截 8/8，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 英雄烈士纪念设施与人民英雄纪念碑的法律保护：英雄烈士保护法第7条

[English](../../en/topics/constitutional/heroes-martyrs-monument-protection.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/PeopleHeroesMonumentProtection.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-monument-protection.md)

《英雄烈士保护法》第7条规定纪念设施、人民英雄纪念碑地位及法律保护。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：纪念设施、纪念碑象征地位及法律保护范围的具体认定。

## 模型核到的边界

- **第1款**：国家建立保护纪念设施 ∧ 纪念缅怀英雄烈士。
- **第2款**：纪念碑是民族精神象征 ∧ 是永久性纪念设施。
- **第3款**：纪念碑及其名称、碑题、碑文、浮雕、图形、标志等受法律保护。

## 算例与边界

- 第1、2款两要件合取；第3款单要件；按三值语义传播。

## 待法学复核的问题

1. **“人民英雄纪念碑及其名称、碑题、碑文、浮雕、图形、标志”**：保护对象范围。
2. **“永久性纪念设施”**：法律地位与管理主体。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.PeopleHeroesMonumentProtection`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/PeopleHeroesMonumentProtection.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

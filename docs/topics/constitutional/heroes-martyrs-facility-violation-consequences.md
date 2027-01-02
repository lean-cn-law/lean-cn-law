# 侵占、破坏、污损纪念设施的五类法律后果：英雄烈士保护法第28条

[English](../../en/topics/constitutional/heroes-martyrs-facility-violation-consequences.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/MemorialFacilityViolationConsequences.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-facility-violation-consequences.md)

《英雄烈士保护法》第28条规定侵占、破坏、污损纪念设施的责令改正、民事责任、文物法处罚、治安处罚及刑事责任。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：五类后果要件及具体法律适用的认定。

## 模型核到的边界

- **责令改正**：县级以上负责部门。
- **民事责任**：造成损失时依法承担。
- **文物法处罚**：属于文物保护单位时依《文物保护法》。
- **治安管理处罚**：构成违反治安管理行为时公安机关依法处罚。
- **刑事责任**：构成犯罪时依法追究。

## 算例与边界

- 各模型为条件式：条件否定时成立，条件成立且后果成立时成立，条件成立而未后果时否定，条件未定且未后果时未定。

## 待法学复核的问题

1. **“侵占、破坏、污损”**：行为类型与程度。
2. **“文物保护单位”**：核定标准。
3. **“构成违反治安管理行为”**：与治安管理处罚法衔接。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilityViolationConsequences`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/MemorialFacilityViolationConsequences.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

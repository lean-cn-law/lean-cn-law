# 部门及工作人员渎职的处分与刑事责任：英雄烈士保护法第29条

[English](../../en/topics/constitutional/heroes-martyrs-official-misconduct-discipline.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/OfficialMisconductAndDiscipline.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-official-misconduct-discipline.md)

《英雄烈士保护法》第29条规定三类渎职行为的处分与刑事责任。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：三类行为、处分及犯罪构成的具体认定。

## 模型核到的边界

- **三类行为**：滥用职权、玩忽职守、徇私舞弊任一成立。
- **处分**：无行为 ∨ 依法给予处分。
- **刑事责任**：未构成犯罪 ∨ 依法追究。

## 算例与边界

- 三类行为任一成立即成立；均否定时否定。
- 处分、刑责条件式按三值语义展开。

## 待法学复核的问题

1. **“直接负责的主管人员和其他直接责任人员”**：责任人员范围。
2. **“依法给予处分”**：处分种类。

## 范围与验证

- 模型证明的是第29条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.OfficialMisconductAndDiscipline`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/OfficialMisconductAndDiscipline.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

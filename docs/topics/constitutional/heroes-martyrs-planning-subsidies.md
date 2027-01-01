# 纪念设施规划保护、文物保护单位核定与中央财政补助：英雄烈士保护法第8条

[English](../../en/topics/constitutional/heroes-martyrs-planning-subsidies.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/MemorialFacilitiesPlanningAndSubsidies.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-planning-subsidies.md)

《英雄烈士保护法》第8条规定纪念设施规划保护、文物保护单位核定及中央财政对四类地区补助。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：规划、保护管理、文物单位核定及四类地区补助的具体认定。

## 模型核到的边界

- **第1款**：纳入规划 ∧ 加强保护管理 ∧ 重要设施依法核定文物保护单位。
- **第2款**：不属四类地区 ∨ 中央财政按国家规定补助修缮保护。

## 算例与边界

- 第1款三项合取；第2款条件式：条件否定时成立，条件成立且补助时成立，条件成立未补助时否定，条件未定未补助时未定。

## 待法学复核的问题

1. **“具有重要纪念意义、教育意义”**：核定标准。
2. **“革命老区、民族地区、边疆地区、贫困地区”**：范围界定。

## 范围与验证

- 模型证明的是第8条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilitiesPlanningAndSubsidies`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/MemorialFacilitiesPlanningAndSubsidies.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 立法目的：英雄烈士保护法第1条

[English](../../en/topics/constitutional/heroes-martyrs-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/Purpose.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-purpose.md)

《英雄烈士保护法》第1条规定加强对英雄烈士保护、维护社会公共利益、传承弘扬精神、培育核心价值观、激发精神力量五项目的。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：五项目的的具体认定。

## 模型核到的边界

- **第1条**：加强保护 ∧ 维护公共利益 ∧ 传承弘扬精神 ∧ 培育核心价值观 ∧ 激发精神力量。

## 算例与边界

- 五项全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“社会公共利益”**：范围。
2. **“英雄烈士精神、爱国主义精神”**：内涵。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/Purpose.lean --check-downstream`：生成 17 个候选（17 有效、0 无效），拦截 17/17，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 安葬英雄烈士的送迎、安葬仪式：英雄烈士保护法第11条

[English](../../en/topics/constitutional/heroes-martyrs-burial-ceremony.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/BurialCeremony.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-burial-ceremony.md)

《英雄烈士保护法》第11条规定安葬英雄烈士时，县级以上政府、军队有关部门举行庄严肃穆文明节俭的送迎安葬仪式。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：仪式主体、仪式及庄严肃穆文明节俭的具体认定。

## 模型核到的边界

- **第11条**：举行送迎安葬仪式 ∧ 仪式庄严肃穆文明节俭。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“送迎、安葬仪式”**：仪式形式与主持主体。
2. **“庄严、肃穆、文明、节俭”**：评价标准。

## 范围与验证

- 模型证明的是第11条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.BurialCeremony`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/BurialCeremony.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

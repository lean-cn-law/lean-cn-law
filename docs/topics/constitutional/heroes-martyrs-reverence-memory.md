# 尊崇铭记与历史功勋：英雄烈士保护法第2条

[English](../../en/topics/constitutional/heroes-martyrs-reverence-memory.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/ReverenceAndHistoricalMemory.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-reverence-memory.md)

《英雄烈士保护法》第2条规定国家和人民尊崇铭记英雄烈士牺牲贡献，以及近代英烈的历史功勋与永垂精神。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：尊崇铭记、英雄烈士范围及功勋精神的认定。

## 模型核到的边界

- **第2条第1款**：国家和人民永远尊崇、铭记英雄烈士牺牲和贡献。
- **第2条第2款**：属于所定英雄烈士 ∧ 功勋彪炳史册，精神永垂不朽。

## 算例与边界

- 第1款单要件成立/否定/未定；第2款两要件全部成立时成立，任一否定时否定，其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“英雄烈士”**：范围界定。
2. **“精神永垂不朽”**：评价性表述的规范含义。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.ReverenceAndHistoricalMemory`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/ReverenceAndHistoricalMemory.lean --check-downstream`：生成 8 个候选（8 有效、0 无效），拦截 8/8，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 各级人民政府、有关部门及军队的保护职责与经费预算：英雄烈士保护法第4条

[English](../../en/topics/constitutional/heroes-martyrs-government-protection.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/GovernmentProtectionDuties.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-government-protection.md)

《英雄烈士保护法》第4条规定各级政府、县级以上部门、军队有关部门的保护职责及经费预算。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：各级政府、部门职责、军队规定及预算经费的具体认定。

## 模型核到的边界

- **第1款**：加强保护 ∧ 宣传弘扬纳入精神文明建设。
- **第2款**：县级以上负责部门和有关部门依法履职。
- **第3款**：军队有关部门按规定做好保护工作。
- **第4款**：县级以上政府将保护经费列入本级预算。

## 算例与边界

- 第1款两要件合取；其余各款单要件；按三值语义传播。

## 待法学复核的问题

1. **“负责英雄烈士保护工作的部门”**：具体部门。
2. **“军队有关部门按照国务院、中央军事委员会的规定”**：军地职责划分。

## 范围与验证

- 模型证明的是第4条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.GovernmentProtectionDuties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/GovernmentProtectionDuties.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

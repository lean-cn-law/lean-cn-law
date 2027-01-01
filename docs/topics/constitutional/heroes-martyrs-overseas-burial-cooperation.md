# 英雄烈士国外安葬的祭扫与遗骸遗物史料收集合作：英雄烈士保护法第14条

[English](../../en/topics/constitutional/heroes-martyrs-overseas-burial-cooperation.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/OverseasBurialAndCooperation.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-overseas-burial-cooperation.md)

《英雄烈士保护法》第14条规定国外安葬时驻外机构组织祭扫及国际合作查找收集遗骸遗物史料、修缮保护国外纪念设施。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：国外安葬、驻外祭扫、遗骸遗物史料及国外设施修缮保护的具体认定。

## 模型核到的边界

- **第1款**：不在国外安葬 ∨ 驻外机构结合驻在国实际情况组织祭扫。
- **第2款**：通过合作查找收集遗骸遗物史料 ∧ 加强国外纪念设施修缮保护。

## 算例与边界

- 第1款条件式：国外安葬且未组织祭扫时否定，其他情形按三值语义传播；第2款两要件合取。

## 待法学复核的问题

1. **“结合驻在国实际情况”**：裁量因素。
2. **“有关国家”**：合作范围与形式。

## 范围与验证

- 模型证明的是第14条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.OverseasBurialAndCooperation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/OverseasBurialAndCooperation.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

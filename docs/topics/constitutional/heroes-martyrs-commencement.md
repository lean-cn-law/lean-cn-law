# 施行日期：英雄烈士保护法第30条

[English](../../en/topics/constitutional/heroes-martyrs-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/Commencement.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-commencement.md)

《英雄烈士保护法》第30条规定本法自2018年5月1日起施行。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：施行日期与施行事实的具体认定。

## 模型核到的边界

- **第30条**：施行日期为2018-05-01 ∧ 本法自2018年5月1日起施行。

## 算例与边界

- 日期为2018-05-01 且施行事实成立时成立；2018-04-30、2018-05-02、2019-05-01、2018-04-27 否定；非法日期失败关闭。

## 待法学复核的问题

1. **“2018年5月1日起施行”**：是否包括当日。
2. 公布日期（2018-04-27）与施行日期关系。

## 范围与验证

- 模型证明的是第30条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.Commencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/Commencement.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

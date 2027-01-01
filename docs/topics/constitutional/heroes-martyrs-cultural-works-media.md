# 文化、新闻出版、广电、电影、网信部门鼓励支持英雄烈士题材作品：英雄烈士保护法第18条

[English](../../en/topics/constitutional/heroes-martyrs-cultural-works-media.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/CulturalWorksAndMediaSupport.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-cultural-works-media.md)

《英雄烈士保护法》第18条规定相关部门鼓励支持英雄烈士题材优秀作品创作生产和宣传推广。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：相关部门、题材作品及鼓励支持的具体认定。

## 模型核到的边界

- **第18条**：文化、新闻出版、广播电视、电影、网信等部门鼓励支持英雄烈士题材优秀作品创作生产和宣传推广。

## 算例与边界

- 单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“优秀文学艺术作品”**：优秀标准。
2. **“宣传推广”**：支持措施范围。

## 范围与验证

- 模型证明的是第18条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.CulturalWorksAndMediaSupport`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/CulturalWorksAndMediaSupport.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

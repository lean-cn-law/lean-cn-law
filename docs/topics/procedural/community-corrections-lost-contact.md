# 失去联系的查找、配合协助与后续处理：社区矫正法第30条

[English](../../en/topics/procedural/community-corrections-lost-contact.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/LostContact.lean) · [映射分片](../../mapping/procedural/community-corrections-lost-contact.md)

《社区矫正法》第30条规定：社区矫正对象失去联系的，社区矫正机构应当立即组织查找，公安机关等有关单位和人员应当予以配合协助。查找到社区矫正对象后，应当区别情形依法作出处理。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“失去联系”“立即组织查找”“公安机关等有关单位和人员”“区别情形依法作出处理”的认定。

## 模型核到的边界

- **第30条第一句（组织查找）**：失去联系 ∧ 立即组织查找。
- **第30条第一句（配合协助）**：失去联系 ∧ 公安机关等有关单位和人员配合协助。
- **第30条第二句（查找后处理）**：查找到 ∧ 区别情形依法处理。

## 算例与边界

- 三组规则均为二要件合取。

## 待法学复核的问题

1. **“失去联系”**：认定。
2. **“区别情形依法作出处理”**：处理方式。
3. **“公安机关等有关单位和人员”**：范围。

## 范围与验证

- 模型证明的是第30条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LostContact`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LostContact.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

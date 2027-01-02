# 表彰、奖励：社区矫正法第7条

[English](../../en/topics/procedural/community-corrections-commendation.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/Commendation.lean) · [映射分片](../../mapping/procedural/community-corrections-commendation.md)

《社区矫正法》第7条规定：对在社区矫正工作中做出突出贡献的组织、个人，按照国家有关规定给予表彰、奖励。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“做出突出贡献”“组织、个人”“按照国家有关规定”“表彰、奖励”的认定。

## 模型核到的边界

- **第7条**：做出突出贡献 ∧ 组织、个人 ∧ 按照国家有关规定给予表彰、奖励。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“做出突出贡献”**：标准。
2. **“按照国家有关规定”**：依据。
3. **“表彰、奖励”**：种类。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Commendation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Commendation.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

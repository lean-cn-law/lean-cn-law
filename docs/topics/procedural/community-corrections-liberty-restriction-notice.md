# 限制人身自由情形的通知义务：社区矫正法第32条

[English](../../en/topics/procedural/community-corrections-liberty-restriction-notice.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/LibertyRestrictionNotice.lean) · [映射分片](../../mapping/procedural/community-corrections-liberty-restriction-notice.md)

《社区矫正法》第32条规定：社区矫正对象有被依法决定拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形的，有关机关应当及时通知社区矫正机构。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“被依法决定拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形”“有关机关”“及时”的认定。

## 模型核到的边界

- **第32条**：对象有被依法限制人身自由情形 ∧ 有关机关及时通知社区矫正机构。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“限制人身自由情形”**：范围。
2. **“有关机关”**：范围。
3. **“及时”**：时限。

## 范围与验证

- 模型证明的是第32条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LibertyRestrictionNotice`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LibertyRestrictionNotice.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

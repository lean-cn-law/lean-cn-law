# 合法权益保障与申诉、控告、检举：社区矫正法第34条

[English](../../en/topics/procedural/community-corrections-rights-remedy.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/RightsRemedy.lean) · [映射分片](../../mapping/procedural/community-corrections-rights-remedy.md)

《社区矫正法》第34条规定：开展社区矫正工作，应当保障社区矫正对象的合法权益。社区矫正的措施和方法应当避免对社区矫正对象的正常工作和生活造成不必要的影响；非依法律规定，不得限制或者变相限制社区矫正对象的人身自由。社区矫正对象认为其合法权益受到侵害的，有权向人民检察院或者有关机关申诉、控告和检举。受理机关应当及时办理，并将办理结果告知申诉人、控告人和检举人。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“合法权益”“不必要的”“非依法律规定”“变相限制人身自由”“认为其合法权益受到侵害”“及时办理”的认定。

## 模型核到的边界

- **第34条第一款**：保障权益 ∧ 避免不必要影响 ∧ 非依法律不得限制自由。
- **第34条第二款（申诉权）**：认为权益受侵害 ∧ 向检察院或有关机关申诉、控告、检举。
- **第34条第二款（办理告知）**：及时办理 ∧ 告知办理结果。

## 算例与边界

- 各款为合取结构：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“合法权益”“不必要的”**：标准。
2. **“变相限制人身自由”**：认定。
3. **“有关机关”“及时办理”**：范围与时限。

## 范围与验证

- 模型证明的是第34条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.RightsRemedy`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.RightsRemedy.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 矫正小组的确定、组成与女性成员要求：社区矫正法第25条

[English](../../en/topics/procedural/community-corrections-correction-group.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/CorrectionGroup.lean) · [映射分片](../../mapping/procedural/community-corrections-correction-group.md)

《社区矫正法》第25条规定：社区矫正机构应当根据社区矫正对象的情况，为其确定矫正小组，负责落实相应的矫正方案。根据需要，矫正小组可以由司法所、居民委员会、村民委员会的人员，社区矫正对象的监护人、家庭成员，所在单位或者就读学校的人员以及社会工作者、志愿者等组成。社区矫正对象为女性的，矫正小组中应有女性成员。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“社区矫正对象的情况”“根据需要”“组成人员范围”“女性成员”的认定。

## 模型核到的边界

- **第25条第一款**：根据对象情况 ∧ 确定矫正小组 ∧ 负责落实方案。
- **第25条第二款第一句**：根据需要 ∧ 属于列明人员范围 → 组成资格。
- **第25条第二款第二句**：对象为女性 ∧ 小组有女性成员。

## 算例与边界

- 各款为合取结构：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“根据需要”**：组成裁量。
2. **“组成人员范围”**：范围。
3. **“女性成员”**：人数要求。

## 范围与验证

- 模型证明的是第25条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionGroup`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionGroup.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

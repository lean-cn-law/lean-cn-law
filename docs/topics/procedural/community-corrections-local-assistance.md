# 居民委员会、村民委员会及有关主体的协助义务：社区矫正法第12条

[English](../../en/topics/procedural/community-corrections-local-assistance.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/LocalAssistance.lean) · [映射分片](../../mapping/procedural/community-corrections-local-assistance.md)

《社区矫正法》第12条规定：居民委员会、村民委员会依法协助社区矫正机构做好社区矫正工作。社区矫正对象的监护人、家庭成员，所在单位或者就读学校应当协助社区矫正机构做好社区矫正工作。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“居民委员会、村民委员会”“依法协助”“监护人、家庭成员，所在单位或者就读学校”“协助”“做好社区矫正工作”的认定。

## 模型核到的边界

- **第12条第一款**：居民委员会、村民委员会 ∧ 依法协助社区矫正机构 ∧ 做好社区矫正工作。
- **第12条第二款**：监护人、家庭成员，所在单位或者就读学校 ∧ 协助社区矫正机构 ∧ 做好社区矫正工作。

## 算例与边界

- 各款三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“依法协助”**：范围。
2. **“所在单位或者就读学校”**：认定。
3. **“做好社区矫正工作”**：标准。

## 范围与验证

- 模型证明的是第12条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LocalAssistance`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LocalAssistance.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

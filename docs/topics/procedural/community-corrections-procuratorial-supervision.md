# 人民检察院的纠正意见、检察建议与书面回复：社区矫正法第62条

[English](../../en/topics/procedural/community-corrections-procuratorial-supervision.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/ProcuratorialSupervision.lean) · [映射分片](../../mapping/procedural/community-corrections-procuratorial-supervision.md)

《社区矫正法》第62条规定：人民检察院发现社区矫正工作违反法律规定的，应当依法提出纠正意见、检察建议。有关单位应当将采纳纠正意见、检察建议的情况书面回复人民检察院，没有采纳的应当说明理由。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“社区矫正工作违反法律规定”“纠正意见、检察建议”“采纳情况”“书面回复”“说明理由”的认定。

## 模型核到的边界

- **第62条第一句**：检察院发现违法 ∧ 提出纠正意见、检察建议。
- **第62条第二句**：有关单位收到意见建议 ∧ 书面回复采纳情况 ∧ 未采纳说明理由。

## 算例与边界

- 二要件、三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“纠正意见、检察建议”**：形式与效力。
2. **“采纳情况”**：回复内容。
3. **“没有采纳的应当说明理由”**：审查。

## 范围与验证

- 模型证明的是第62条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ProcuratorialSupervision`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ProcuratorialSupervision.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

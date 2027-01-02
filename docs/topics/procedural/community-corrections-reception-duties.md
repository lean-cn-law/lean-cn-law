# 接收、核对与宣告义务：社区矫正法第22条

[English](../../en/topics/procedural/community-corrections-reception-duties.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/ReceptionDuties.lean) · [映射分片](../../mapping/procedural/community-corrections-reception-duties.md)

《社区矫正法》第22条规定：社区矫正机构应当依法接收社区矫正对象，核对法律文书、核实身份、办理接收登记、建立档案，并宣告社区矫正对象的犯罪事实、执行社区矫正的期限以及应当遵守的规定。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“依法接收社区矫正对象”“法律文书”“身份”“接收登记”“档案”“犯罪事实”“执行社区矫正的期限”“应当遵守的规定”的认定。

## 模型核到的边界

- **第22条（接收、核对与建档）**：六要件合取。
- **第22条（宣告内容）**：三要件合取。

## 算例与边界

- 六要件与三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“依法接收社区矫正对象”**：条件。
2. **“核对法律文书、核实身份、办理接收登记、建立档案”**：具体要求。
3. **“宣告犯罪事实、执行社区矫正的期限以及应当遵守的规定”**：方式与效力。

## 范围与验证

- 模型证明的是第22条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ReceptionDuties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ReceptionDuties.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 对社区矫正工作人员及其近亲属的侵害行为：社区矫正法第60条

[English](../../en/topics/procedural/community-corrections-staff-retaliation.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/StaffRetaliation.lean) · [映射分片](../../mapping/procedural/community-corrections-staff-retaliation.md)

《社区矫正法》第60条规定：社区矫正对象殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关依法给予治安管理处罚。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“殴打、威胁、侮辱、骚扰、报复”“工作人员和其他依法参与社区矫正工作的人员及其近亲属”“构成犯罪”“尚不构成犯罪”“治安管理处罚”的认定。

## 模型核到的边界

- **第60条第一句**：实施上述行为 ∧ 构成犯罪 ∧ 依法追究刑事责任。
- **第60条第二句**：实施上述行为 ∧ 尚不构成犯罪 ∧ 公安机关依法给予治安管理处罚。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“近亲属”**：范围。
2. **“构成犯罪”**：与刑法衔接。
3. **“尚不构成犯罪”**：认定。

## 范围与验证

- 模型证明的是第60条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StaffRetaliation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StaffRetaliation.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

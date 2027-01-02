# 考核奖惩与考核结果的作用：社区矫正法第28条

[English](../../en/topics/procedural/community-corrections-assessment-reward-punishment.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/AssessmentRewardPunishment.lean) · [映射分片](../../mapping/procedural/community-corrections-assessment-reward-punishment.md)

《社区矫正法》第28条规定：社区矫正机构根据社区矫正对象的表现，依照有关规定对其实施考核奖惩。社区矫正对象认罪悔罪、遵守法律法规、服从监督管理、接受教育表现突出的，应当给予表扬。社区矫正对象违反法律法规或者监督管理规定的，应当视情节依法给予训诫、警告、提请公安机关予以治安管理处罚，或者依法提请撤销缓刑、撤销假释、对暂予监外执行的收监执行。对社区矫正对象的考核结果，可以作为认定其是否确有悔改表现或者是否严重违反监督管理规定的依据。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“社区矫正对象的表现”“有关规定”“认罪悔罪”“表现突出”“视情节”“各类处理措施”“考核结果”的认定。

## 模型核到的边界

- **第28条第一款第一句**：根据表现 ∧ 依照有关规定考核奖惩。
- **第28条第一款第二句**：认罪悔罪 ∧ 遵守法律法规 ∧ 服从监督管理 ∧ 接受教育表现突出。
- **第28条第一款第三句**：违反法律法规或者监督管理规定 ∧ 视情节依法处理。
- **第28条第二款**：考核结果 ∧ 作为认定确有悔改表现或严重违反监督管理规定的依据。

## 算例与边界

- 各款为合取结构：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“视情节”**：裁量标准。
2. **“训诫、警告、提请治安管理处罚、提请撤销缓刑、撤销假释、收监执行”**：适用条件。
3. **“考核结果”**：形式与效力。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.AssessmentRewardPunishment`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.AssessmentRewardPunishment.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

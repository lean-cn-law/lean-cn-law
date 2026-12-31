# 调查评估与协助义务：社区矫正法第18条

[English](../../en/topics/procedural/community-corrections-investigation-assessment.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/InvestigationAssessment.lean) · [映射分片](../../mapping/procedural/community-corrections-investigation-assessment.md)

《社区矫正法》第18条规定：社区矫正决定机关根据需要，可以委托社区矫正机构或者有关社会组织对被告人或者罪犯的社会危险性和对所居住社区的影响，进行调查评估，提出意见，供决定社区矫正时参考。居民委员会、村民委员会等组织应当提供必要的协助。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“社区矫正决定机关”“社区矫正机构或者有关社会组织”“社会危险性和对所居住社区的影响”“必要的协助”的认定与调查评估的具体实施。

## 模型核到的边界

- **第18条第一句（调查评估委托）**：根据需要 ∧ 委托社区矫正机构或者有关社会组织 ∧ 对被告人或者罪犯的社会危险性和对所居住社区的影响进行调查评估 → 调查评估委托要求成立。
- **第18条第二句（协助义务）**：居民委员会、村民委员会等组织 → 应当提供必要的协助。

## 算例与边界

- 第一句三要件合取；第二句单条件适用对象。

## 待法学复核的问题

1. **“根据需要”**：裁量标准。
2. **“社区矫正机构或者有关社会组织”**：范围。
3. **“社会危险性和对所居住社区的影响”**：评估内容。
4. **“必要的协助”**：范围。

## 范围与验证

- 模型证明的是第18条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InvestigationAssessment`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InvestigationAssessment.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

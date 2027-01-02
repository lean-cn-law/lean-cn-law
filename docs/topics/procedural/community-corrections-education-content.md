# 法治道德教育与因人施教：社区矫正法第36条

[English](../../en/topics/procedural/community-corrections-education-content.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/EducationContent.lean) · [映射分片](../../mapping/procedural/community-corrections-education-content.md)

《社区矫正法》第36条规定：社区矫正机构根据需要，对社区矫正对象进行法治、道德等教育，增强其法治观念，提高其道德素质和悔罪意识。对社区矫正对象的教育应当根据其个体特征、日常表现等实际情况，充分考虑其工作和生活情况，因人施教。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“根据需要”“法治、道德等教育”“法治观念”“道德素质和悔罪意识”“个体特征、日常表现等实际情况”“因人施教”的认定。

## 模型核到的边界

- **第36条第一款**：根据需要 ∧ 法治、道德等教育 ∧ 增强法治观念 ∧ 提高道德素质和悔罪意识。
- **第36条第二款**：根据个体特征、日常表现等实际情况 ∧ 充分考虑工作和生活情况 ∧ 因人施教。

## 算例与边界

- 四要件与三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“根据需要”**：裁量。
2. **“法治观念”“道德素质和悔罪意识”**：衡量。
3. **“因人施教”**：要求。

## 范围与验证

- 模型证明的是第36条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EducationContent`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EducationContent.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

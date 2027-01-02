# 招收公务员、学生徇私舞弊罪：刑法第418条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-recruitment-favoritism.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/RecruitmentFavoritismCrime.lean) · [映射分片](../../mapping/criminal/criminal-recruitment-favoritism.md)

《刑法》第418条规定：国家机关工作人员在招收公务员、学生工作中徇私舞弊，情节严重的，处三年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百一十八条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“国家机关工作人员”“招收公务员、学生工作”“徇私舞弊”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第418条（构成要件）**：（在招收公务员工作中徇私舞弊 ∨ 在招收学生工作中徇私舞弊） ∧ 情节严重 → 构成要件成立。
- **第418条有期徒刑幅度**：三年以下 = 6–36 个月（拘役不在本模型）。

## 算例与边界

- 择一 + 合取：情节严重成立时，两种行为至少一项成立 → 成立；情节严重否定或两种行为均否定 → 否定；情节严重成立时，一种行为未定且另一种成立 → 成立，一种行为未定且另一种否定 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“招收公务员、学生工作”**：范围（公务员录用、高校招生等）。
2. **“徇私舞弊”**：行为形式。
3. **“情节严重”**：认定标准。
4. **与组织考试作弊罪等的界限**：留待法学复核。

## 范围与验证

- 模型证明的是第418条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RecruitmentFavoritismCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RecruitmentFavoritismCrime.lean --check-downstream`：生成 23 个候选（23 有效、0 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 专利公共服务与实施运用：专利法第48条

[English](../../en/topics/civil-commercial/patent-public-service-promotion.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentPublicServicePromotion.lean) · [映射分片](../../mapping/civil-commercial/patent-public-service-promotion.md)

《专利法》第48条规定专利行政部门和地方专利管理部门会同同级相关部门加强专利公共服务、促进专利实施和运用。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `Patent*` 各模块不重复。
- 未纳入：措施、服务及实施运用促进的具体认定。

## 模型核到的边界

- **第48条**：会同同级相关部门采取措施 ∧ 加强专利公共服务 ∧ 促进专利实施和运用。

## 算例与边界

- 三项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“同级相关部门”**：具体部门范围及协同义务。
2. **“专利公共服务”**：是否包括信息检索、评估、导航等公共服务平台。

## 范围与验证

- 模型证明的是第48条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicServicePromotion`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentPublicServicePromotion.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

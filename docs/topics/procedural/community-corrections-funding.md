# 社区矫正经费保障：社区矫正法第6条

[English](../../en/topics/procedural/community-corrections-funding.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/Funding.lean) · [映射分片](../../mapping/procedural/community-corrections-funding.md)

《社区矫正法》第6条规定：各级人民政府应当将社区矫正经费列入本级政府预算。居民委员会、村民委员会和其他社会组织依法协助社区矫正机构开展工作所需的经费应当按照规定列入社区矫正机构本级政府预算。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“各级人民政府”“社区矫正经费”“本级政府预算”“依法协助社区矫正机构开展工作”“按照规定”的认定。

## 模型核到的边界

- **第6条第一款**：各级人民政府 ∧ 将社区矫正经费列入本级政府预算 → 要求成立。
- **第6条第二款**：居民委员会、村民委员会和其他社会组织 ∧ 依法协助社区矫正机构开展工作 ∧ 所需经费按照规定列入社区矫正机构本级政府预算 → 要求成立。

## 算例与边界

- 二要件与三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“社区矫正经费”**：范围。
2. **“本级政府预算”**：层级。
3. **“按照规定”**：依据。

## 范围与验证

- 模型证明的是第6条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Funding`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Funding.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

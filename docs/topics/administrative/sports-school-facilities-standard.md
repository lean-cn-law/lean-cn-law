# 学校体育场地设施配置与保护：体育法第32条

[English](../../en/topics/administrative/sports-school-facilities-standard.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SchoolSportsFacilitiesStandard.lean) · [映射分片](../../mapping/administrative/sports-school-facilities-standard.md)

《体育法》第32条规定：学校应当按照国家有关标准配置体育场地、设施和器材，并定期进行检查、维护，适时予以更新。学校体育场地必须保障体育活动需要，不得随意占用或者挪作他用。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：国家标准、检查维护更新、场地保障与禁止占用的具体认定。

## 模型核到的边界

- **第32条**：按国家标准配置场地设施器材 ∧ 定期检查维护更新 ∧ 场地保障体育活动需要 ∧ 不得随意占用或挪作他用。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“国家有关标准”**：标准名称与版本。
2. **“随意占用或者挪作他用”**：认定与责任。

## 范围与验证

- 模型证明的是第32条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

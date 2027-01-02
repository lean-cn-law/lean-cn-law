# 体育用品制造业升级、体育服务业培育与产业优惠：体育法第71条

[English](../../en/topics/administrative/sports-industry-upgrading.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsIndustryUpgrading.lean) · [映射分片](../../mapping/administrative/sports-industry-upgrading.md)

《体育法》第71条规定：国家支持体育用品制造业创新发展，鼓励企业加大研发投入，采用新技术、新工艺、新材料，促进体育用品制造业转型升级。国家培育健身休闲、竞赛表演、场馆服务、体育经纪、体育培训等服务业态，提高体育服务业水平和质量。符合条件的体育产业，依法享受财政、税收、土地等优惠政策。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：创新、研发投入、转型升级、服务业态、服务质量与优惠政策的具体认定。

## 模型核到的边界

- **第71条**：支持制造业创新发展 ∧ 鼓励研发投入、采用新技术新工艺新材料 ∧ 促进转型升级 ∧ 培育服务业态 ∧ 提高服务业水平质量 ∧ 符合条件产业享受优惠政策。

## 算例与边界

- 六要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“符合条件”**：条件清单与认定程序。
2. **“等优惠政策”**：优惠形式与期限。

## 范围与验证

- 模型证明的是第71条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsIndustryUpgrading`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsIndustryUpgrading.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

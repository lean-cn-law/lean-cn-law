# 体育组织的发展与国际交流：体育法第61条

[English](../../en/topics/administrative/sports-organizations-development.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsOrganizationsDevelopment.lean) · [映射分片](../../mapping/administrative/sports-organizations-development.md)

《体育法》第61条规定：国家鼓励、支持体育组织依照法律法规和章程开展体育活动，推动体育事业发展。国家鼓励体育组织积极参加国际体育交流合作，参与国际体育运动规则的制定。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：鼓励支持、国际交流合作与规则制定的具体认定。

## 模型核到的边界

- **第61条**：鼓励支持体育组织依规开展活动 ∧ 推动体育事业发展 ∧ 鼓励参加国际体育交流合作 ∧ 参与国际体育运动规则制定。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“依照法律法规和章程”**：章程效力与自治边界。
2. **“参与国际体育运动规则的制定”**：参与方式与主体。

## 范围与验证

- 模型证明的是第61条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsOrganizationsDevelopment`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsOrganizationsDevelopment.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

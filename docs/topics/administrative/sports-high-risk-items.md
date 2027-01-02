# 高危险性体育项目经营：体育法第105条

[English](../../en/topics/administrative/sports-high-risk-items.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/HighRiskSportsItems.lean) · [映射分片](../../mapping/administrative/sports-high-risk-items.md)

《体育法》第105条规定：经营高危险性体育项目，应当符合下列条件，并向县级以上地方人民政府体育行政部门提出申请：（一）相关体育设施符合国家标准；（二）具有达到规定数量的取得相应国家职业资格证书或者职业技能等级证书的社会体育指导人员和救助人员；（三）具有相应的安全保障、应急救援制度和措施。县级以上地方人民政府体育行政部门应当自收到申请之日起三十日内进行实地核查，并作出批准或者不予批准的决定。予以批准的，应当发给许可证；不予批准的，应当书面通知申请人并说明理由。国务院体育行政部门会同有关部门制定、调整高危险性体育项目目录并予以公布。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：高危项目条件、申请、三十日时限、决定与目录的具体认定。

## 模型核到的边界

- **第105条**：设施符合国家标准 ∧ 有规定数量持证指导人员和救助人员 ∧ 有安全保障与应急救援制度和措施 ∧ 向体育行政部门申请 ∧ 三十日内实地核查并决定 ∧ 批准发证或不予批准书面通知说明理由 ∧ 公布高危项目目录。

## 算例与边界

- 七要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“三十日内”**：期限起算与逾期处理。
2. **“达到规定数量”**：数量标准与证书类型。

## 范围与验证

- 模型证明的是第105条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

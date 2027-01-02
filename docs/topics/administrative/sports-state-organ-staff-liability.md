# 国家机关及其工作人员违法责任：体育法第109条

[English](../../en/topics/administrative/sports-state-organ-staff-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/StateOrganStaffLiability.lean) · [映射分片](../../mapping/administrative/sports-state-organ-staff-liability.md)

《体育法》第109条规定：国家机关及其工作人员违反本法规定，有下列行为之一的，由其所在单位、主管部门或者上级机关责令改正；对负有责任的领导人员和直接责任人员依法给予处分：（一）对违法行为不依法查处的；（二）侵占、挪用、截留、克扣、私分体育资金的；（三）在组织体育赛事活动时，有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的；（四）其他不依法履行职责的行为。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：四项列举行为的具体认定与处分种类。

## 模型核到的边界

- **第109条**：国家机关及其工作人员违反本法规定 ∧ 有列举行为之一 ∧ 责令改正 ∧ 对责任人员依法给予处分。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“其他不依法履行职责的行为”**：兜底范围。
2. **“处分”**：处分种类与依据。

## 范围与验证

- 模型证明的是第109条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

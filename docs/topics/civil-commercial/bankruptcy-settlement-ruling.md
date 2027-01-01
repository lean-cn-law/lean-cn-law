# 和解裁定、公告与担保权行使：企业破产法第96条

[English](../../en/topics/civil-commercial/bankruptcy-settlement-ruling.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/SettlementRulingAndSecuredRights.lean) · [映射分片](../../mapping/civil-commercial/bankruptcy-settlement-ruling.md)

《企业破产法》第96条规定：人民法院经审查认为和解申请符合本法规定的，应当裁定和解，予以公告，并召集债权人会议讨论和解协议草案。对债务人的特定财产享有担保权的权利人，自人民法院裁定和解之日起可以行使权利。

## 法源与范围

- 《中华人民共和国企业破产法》（cn_03_020，2006-08-27 通过，2007-06-01 施行）。
- 与既有 `Bankruptcy` 模块不重复。
- 未纳入：申请符合性、裁定、公告、会议召集、担保权人与权利行使时点的具体认定。

## 模型核到的边界

- **第96条第1款**：和解申请符合本法 ∧ 裁定和解 ∧ 予以公告 ∧ 召集债权人会议讨论和解协议草案。
- **第96条第2款**：对债务人特定财产享有担保权的权利人 ∧ 自裁定和解之日起可以行使权利。

## 算例与边界

- 两款分别建模，均为合取要件。

## 待法学复核的问题

1. **“符合本法规定”**：和解申请审查标准。
2. **“可以行使权利”**：担保权恢复行使与限制。

## 范围与验证

- 模型证明的是第96条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.SettlementRulingAndSecuredRights`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Bankruptcy/SettlementRulingAndSecuredRights.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

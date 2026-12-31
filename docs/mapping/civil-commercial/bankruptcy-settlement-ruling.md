## 《企业破产法》第九十六条：和解裁定、公告与担保权行使

《中华人民共和国企业破产法》（cn_03_020，2006-08-27 通过，2007-06-01 施行）第九十六条：人民法院经审查认为和解申请符合本法规定的，应当裁定和解，予以公告，并召集债权人会议讨论和解协议草案。对债务人的特定财产享有担保权的权利人，自人民法院裁定和解之日起可以行使权利。

模块 `CnLaw.Semantics.CivilCommercial.Bankruptcy.SettlementRulingAndSecuredRights`，命名空间 `CnLaw.Semantics.Bankruptcy.SettlementRulingAndSecuredRights`。与既有 `Bankruptcy` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第96条第1款 | 和解申请符合本法 ∧ 裁定和解 ∧ 予以公告 ∧ 召集债权人会议讨论和解协议草案 → 第96条第1款要求成立。 | `art96_settlement_ruling_iff`, `art96_settlement_ruling_negated_iff`, `art96_settlement_ruling_edges` |
| 第96条第2款 | 对债务人特定财产享有担保权的权利人 ∧ 自裁定和解之日起可以行使权利 → 第96条第2款要求成立。 | `art96_secured_rights_iff`, `art96_secured_rights_negated_iff`, `art96_secured_rights_edges` |

**未纳入本模块。** 申请符合性、裁定、公告、会议召集、担保权人与权利行使时点的具体认定，均由外部规范或事实核定。

**适用说明。** 第96条分两款核验，均为合取要件。两处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.SettlementRulingAndSecuredRights`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.SettlementRulingAndSecuredRights.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/enterprise_bankruptcy_law.md` 第九十六条；全国覆盖登记见 [`data/semantic_coverage/bankruptcy-settlement-ruling.json`](../../../data/semantic_coverage/bankruptcy-settlement-ruling.json)。

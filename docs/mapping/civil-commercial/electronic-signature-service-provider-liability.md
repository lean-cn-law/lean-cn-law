## 《电子签名法》第三十一条：电子认证服务提供者违法行为的责令改正、吊销许可、十年禁业与公告通知

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第三十一条规定电子认证服务提供者不遵守业务规则、未妥善保存信息或其他违法行为的责令限期改正，逾期未改正吊销许可，直接负责主管人员和其他直接责任人员十年内不得从事电子认证服务，以及吊销后公告并通知工商行政管理部门。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第31条（三类违法行为） | 不遵守规则、未妥善保存信息、其他违法行为任一成立 → 行为成立。 | `art31_violation_iff`, `art31_violation_negated_iff`, `art31_violation_edges` |
| 第31条（责令限期改正） | 无违法行为 ∨ 国务院信息产业主管部门责令限期改正 → 要求成立。 | `art31_corrective_order_iff`, `art31_corrective_order_negated_iff`, `art31_corrective_order_edges` |
| 第31条（吊销许可证书） | 未逾期未改正 ∨ 吊销电子认证许可证书 → 要求成立。 | `art31_license_revocation_iff`, `art31_license_revocation_negated_iff`, `art31_license_revocation_edges` |
| 第31条（十年禁业） | 未吊销 ∨ 吊销后直接负责人员禁业年数 ≥ 10 → 要求成立。 | `art31_ten_year_ban_iff`, `art31_ten_year_ban_negated_iff`, `art31_ten_year_ban_edges` |
| 第31条（公告通知） | 未吊销 ∨ 吊销后公告并通知工商行政管理部门 → 要求成立。 | `art31_announcement_iff`, `art31_announcement_negated_iff`, `art31_announcement_edges` |

**未纳入本模块。** 违法行为、责令、吊销、禁业人员及公告通知的具体认定，均由外部事实或有权解释核定。

**数值建模。** “十年内不得从事电子认证服务”以精确 `Nat` 禁业年数 `prohibitionYearsForResponsiblePersonnel ≥ 10` 建模（含第十年）。

**适用说明。** 分项条件式建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/ServiceProviderLiability.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第031条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-service-provider-liability.json`](../../../data/semantic_coverage/electronic-signature-service-provider-liability.json)。

## 《领事特权与豁免条例》第五条：领馆馆舍和馆长寓所及公务规费免纳捐税

《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）第五条规定领馆馆舍和馆长寓所免纳捐税（特定服务所收费用除外），领馆办理公务所收规费和手续费免纳捐税。

模块 `CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptions`，命名空间 `CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptions`。与既有 `ConsularPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第5条第1款免税原则 | 领馆馆舍和馆长寓所免纳捐税 → 免税原则要求成立。 | `art5_premises_exemption_iff`, `art5_premises_exemption_negated_iff`, `art5_premises_exemption_edges` |
| 第5条第1款但书 | 为其提供特定服务所收费用不属于免税范围 → 但书要求成立。 | `art5_service_fee_exception_iff`, `art5_service_fee_exception_negated_iff`, `art5_service_fee_exception_edges` |
| 第5条第2款 | 领馆办理公务所收规费和手续费免纳捐税 → 第2款要求成立。 | `art5_official_fees_exemption_iff`, `art5_official_fees_exemption_negated_iff`, `art5_official_fees_exemption_edges` |

**未纳入本模块。** 馆舍寓所范围、特定服务、规费手续费及税种的认定，均由外部事实或有权解释核定。

**适用说明。** 分款及分句建模，第1款两个模型共用第1款完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/TaxExemptions.lean --check-downstream`（生成 4 个候选：4 有效、0 无效；拦截 4/4，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_019/articles/第005条.md`；全国覆盖登记见 [`data/semantic_coverage/consular-privileges-tax-exemptions.json`](../../../data/semantic_coverage/consular-privileges-tax-exemptions.json)。

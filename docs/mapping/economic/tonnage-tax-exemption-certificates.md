## 《船舶吨税法》第十一条：免税或延长执照期限的证明文件

《中华人民共和国船舶吨税法》（cn_05_051，2017-12-27 通过，2018-07-01 施行）第十一条：符合本法第九条第一款第五项至第九项、第十条规定的船舶，应当提供海事部门、渔业船舶管理部门等部门、机构出具的具有法律效力的证明文件或者使用关系证明文件，申明免税或者延长吨税执照期限的依据和理由。

模块 `CnLaw.Semantics.Economic.TonnageTax.ExemptionCertificateRequirements`，命名空间 `CnLaw.Semantics.Economic.TonnageTax.ExemptionCertificateRequirements`。与既有 `TonnageTax` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第11条（证明文件） | 符合第9条第1款第5至9项或第10条规定 ∧ 提供法定证明文件或使用关系证明文件 ∧ 申明免税或延长执照期限依据和理由 → 第11条要求成立。 | `art11_exemption_certificate_iff`, `art11_exemption_certificate_negated_iff`, `art11_exemption_certificate_edges` |

**未纳入本模块。** 船舶资格、证明文件与申明内容的具体认定，均由外部规范或事实核定。

**适用说明。** 第11条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.TonnageTax.ExemptionCertificateRequirements`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.ExemptionCertificateRequirements.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_051/articles/第011条.md`；全国覆盖登记见 [`data/semantic_coverage/tonnage-tax-exemption-certificates.json`](../../../data/semantic_coverage/tonnage-tax-exemption-certificates.json)。

## 《献血法》第六条：献血动员组织、军队办法与无偿献血证书

《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）第六条分三款规定单位与组织的动员组织义务、现役军人献血办法的制定主体及无偿献血证书发放与补贴。

模块 `CnLaw.Semantics.Administrative.BloodDonation.OrganizationAndCertificates`，命名空间 `CnLaw.Semantics.Administrative.BloodDonation.OrganizationAndCertificates`。与既有 `BloodDonation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第6条第1款（动员和组织适龄公民） | 属于列举单位或组织 ∧ 动员和组织本单位或者本居住区适龄公民参加献血 → 第1款要求成立。 | `art6_organization_mobilization_iff`, `art6_organization_mobilization_negated_iff`, `art6_organization_mobilization_edges` |
| 第6条第2款（军队献血办法） | 由中国人民解放军卫生主管部门制定现役军人献血动员组织办法 → 第2款要求成立。 | `art6_military_donation_measures_iff`, `art6_military_donation_measures_negated_iff`, `art6_military_donation_measures_edges` |
| 第6条第3款（无偿献血证书与补贴） | 发给国务院卫生行政部门制作的无偿献血证书 ∧ 有关单位可以给予适当补贴 → 第3款要求成立。 | `art6_donor_certificate_iff`, `art6_donor_certificate_negated_iff`, `art6_donor_certificate_edges` |

**未纳入本模块。** 单位或组织类别、适龄公民、现役军人献血办法、无偿献血证书与适当补贴的具体认定，均由外部事实或有权解释核定；“可以给予适当补贴”为裁量性规范，由输入事实标明是否给予。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.BloodDonation.OrganizationAndCertificates`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/OrganizationAndCertificates.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_032/articles/第006条.md`；全国覆盖登记见 [`data/semantic_coverage/blood-donation-organization-certificates.json`](../../../data/semantic_coverage/blood-donation-organization-certificates.json)。

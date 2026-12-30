## 《刑法》第四百零三条：滥用管理公司、证券职权罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百零三条（两款）：第1款国家有关主管部门的国家机关工作人员，徇私舞弊，滥用职权，对不符合法律规定条件的公司设立、登记申请或者股票、债券发行、上市申请，予以批准或者登记，致使公共财产、国家和人民利益遭受重大损失的，处五年以下有期徒刑或者拘役。第2款上级部门强令登记机关及其工作人员实施前款行为的，对其直接负责的主管人员，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.CompanySecuritiesApprovalAbuseCrime` · 命名空间 `CnLaw.Semantics.CriminalCompanySecuritiesApprovalAbuse`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第403条第1款（构成要件） | 国家有关主管部门的国家机关工作人员徇私舞弊、滥用职权 ∧ 对不符合条件的公司设立、登记申请或者股票、债券发行、上市申请予以批准或者登记 ∧ 致使公共财产、国家和人民利益遭受重大损失 → 构成要件成立。 | `art403_para1_elements_iff`, `art403_para1_elements_negated_iff`, `art403_para1_elements_edges` |
| 第403条第1款有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art403_para1_fixed_term_bounds_iff`, `art403_para1_fixed_term_bounds_negated_iff`, `art403_para1_fixed_term_bounds_edges` |
| 第403条第2款（构成要件） | 上级部门强令登记机关及其工作人员实施第1款行为 ∧ 系直接负责的主管人员 → 对直接负责的主管人员依照前款处罚。 | `art403_para2_elements_iff`, `art403_para2_elements_negated_iff`, `art403_para2_elements_edges` |
| 第403条第2款有期徒刑幅度 | 依照前款（第1款）规定处罚：五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art403_para2_fixed_term_bounds_iff`, `art403_para2_fixed_term_bounds_negated_iff`, `art403_para2_fixed_term_bounds_edges` |

**未纳入本模块。** “国家有关主管部门的国家机关工作人员”“徇私舞弊”“滥用职权”“不符合法律规定条件的……申请”“公共财产、国家和人民利益遭受重大损失”“上级部门”“直接负责的主管人员”的认定，自首立功、数罪并罚与宣告刑裁量，以及拘役的具体适用，均由外部规范或事实核定。

**适用说明。** 第403条两款分别建模：第1款构成要件为三要件合取，法定刑为五年以下有期徒刑或者拘役；第2款构成要件为“上级部门强令实施第1款行为 ∧ 系直接负责的主管人员”，对直接负责的主管人员依照前款处罚；有期徒刑月数依第45条与第99条核定（6–60）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CompanySecuritiesApprovalAbuseCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CompanySecuritiesApprovalAbuseCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第403条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-company-securities-approval-abuse.json`](../../../data/semantic_coverage/criminal-company-securities-approval-abuse.json)。

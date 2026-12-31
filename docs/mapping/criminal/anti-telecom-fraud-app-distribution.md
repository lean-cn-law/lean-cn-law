## 《反电信网络诈骗法》第二十三条：移动互联网应用程序许可备案、封装分发核验与涉诈应用监测

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：设立移动互联网应用程序应当按照国家有关规定向电信主管部门办理许可或者备案手续。为应用程序提供封装、分发服务的，应当登记并核验应用程序开发运营者的真实身份信息，核验应用程序的功能、用途。公安、电信、网信等部门和电信业务经营者、互联网服务提供者应当加强对分发平台以外途径下载传播的涉诈应用程序重点监测、及时处置。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.AppDistribution`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.AppDistribution`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第23条第一款（许可备案） | 设立移动互联网应用程序 ∧ 向电信主管部门办理许可或者备案手续 → 第23条第一款要求成立。 | `art23_app_filing_iff`, `art23_app_filing_negated_iff`, `art23_app_filing_edges` |
| 第23条第二款（封装分发核验） | 提供封装、分发服务 ∧ 登记并核验开发运营者真实身份信息 ∧ 核验应用程序功能、用途 → 第23条第二款要求成立。 | `art23_app_packaging_distribution_iff`, `art23_app_packaging_distribution_negated_iff`, `art23_app_packaging_distribution_edges` |
| 第23条第三款（平台外涉诈应用监测） | 公安、电信、网信等部门和电信业务经营者、互联网服务提供者 ∧ 加强对分发平台以外途径涉诈应用程序重点监测、及时处置 → 第23条第三款要求成立。 | `art23_non_platform_monitoring_iff`, `art23_non_platform_monitoring_negated_iff`, `art23_non_platform_monitoring_edges` |

**未纳入本模块。** “国家有关规定”“封装、分发服务”“真实身份信息”“应用程序功能、用途”“分发平台以外途径”的认定，均由外部规范或事实核定。

**适用说明。** 第23条三款为二、三、二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.AppDistribution`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.AppDistribution.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第023条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-app-distribution.json`](../../../data/semantic_coverage/anti-telecom-fraud-app-distribution.json)。

# App license/filing, packaging/distribution verification and monitoring of fraud apps: Anti-Telecom Fraud Law Art. 23

[中文](../../../topics/criminal/anti-telecom-fraud-app-distribution.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/AppDistribution.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-app-distribution.md)

Article 23 of the Anti-Telecom and Online Fraud Law provides: 设立移动互联网应用程序应当按照国家有关规定向电信主管部门办理许可或者备案手续。为应用程序提供封装、分发服务的，应当登记并核验应用程序开发运营者的真实身份信息，核验应用程序的功能、用途。公安、电信、网信等部门和电信业务经营者、互联网服务提供者应当加强对分发平台以外途径下载传播的涉诈应用程序重点监测、及时处置。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “State regulations”, “packaging/distribution services”, “real identity information” and “app functions and uses”.

## Boundaries proved by the model

- **Article 23 para. 1**: establishes app ∧ handles license or filing with telecom authority.
- **Article 23 para. 2**: packaging/distribution services ∧ registers/verifies developer identity ∧ verifies functions/uses.
- **Article 23 para. 3**: departments/operators ∧ strengthens monitoring and disposal of fraud apps outside platforms.

## Examples and boundaries

- Two-, three- and two-way conjunctions.

## Questions for legal review

1. **“Packaging/distribution services”**: scope.
2. **“App functions and uses”**: verification standards.
3. **“Outside distribution platforms”**: identification.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 23 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.AppDistribution` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.AppDistribution.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

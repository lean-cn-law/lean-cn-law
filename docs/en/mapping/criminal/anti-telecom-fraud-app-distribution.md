## Anti-Telecom Fraud Law Art. 23: app license/filing, packaging/distribution verification and monitoring of fraud apps

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 23: establishing a mobile app requires license or filing with the telecom authority under State regulations. Providers of packaging/distribution services shall register and verify developer identity and verify app functions and uses. Public security, telecom, cyberspace departments and operators shall strengthen monitoring and timely disposal of fraud apps downloaded outside distribution platforms.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.AppDistribution`, namespace `CnLaw.Semantics.AntiTelecomFraud.AppDistribution`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 23 para. 1 (license or filing) | Establishes mobile app ∧ handles license/filing with telecom authority → para. 1 satisfied. | `art23_app_filing_iff`, `art23_app_filing_negated_iff`, `art23_app_filing_edges` |
| Article 23 para. 2 (packaging/distribution verification) | Provides packaging/distribution services ∧ registers/verifies developer identity ∧ verifies app functions/uses → para. 2 satisfied. | `art23_app_packaging_distribution_iff`, `art23_app_packaging_distribution_negated_iff`, `art23_app_packaging_distribution_edges` |
| Article 23 para. 3 (monitoring non-platform fraud apps) | Relevant departments/operators ∧ strengthens monitoring and timely disposal of fraud apps outside distribution platforms → para. 3 satisfied. | `art23_non_platform_monitoring_iff`, `art23_non_platform_monitoring_negated_iff`, `art23_non_platform_monitoring_edges` |

**Outside this module.** The assessment of “State regulations”, “packaging/distribution services”, “real identity information”, “app functions and uses” and “outside distribution platforms” — all determined by external norms or facts.

**Scope note.** The three paragraphs of Article 23 are two-, three- and two-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.AppDistribution`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.AppDistribution.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第023条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-app-distribution.json`](../../../../data/semantic_coverage/anti-telecom-fraud-app-distribution.json).

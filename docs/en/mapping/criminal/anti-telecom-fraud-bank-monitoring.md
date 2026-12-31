## Anti-Telecom Fraud Law Art. 18: monitoring of abnormal accounts and suspicious transactions, unified system and information use limits

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 18: banks and non-bank payment institutions shall strengthen monitoring of accounts and payment services and establish abnormal account/suspicious transaction monitoring mechanisms. The PBOC shall establish a unified cross-institution AML monitoring system and improve suspicious transaction reporting with public security. Financial institutions shall take necessary risk-based preventive measures. Necessary information may be collected under para. 1 but not used for other purposes without customer authorization.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.BankMonitoring`, namespace `CnLaw.Semantics.AntiTelecomFraud.BankMonitoring`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 18 para. 1 (monitoring mechanism) | Bank/non-bank payment institution ∧ strengthens account/payment monitoring ∧ establishes abnormal/suspicious transaction mechanism → para. 1 satisfied. | `art18_monitoring_system_iff`, `art18_monitoring_system_negated_iff`, `art18_monitoring_system_edges` |
| Article 18 para. 2 (unified cross-institution system) | PBOC coordinates ∧ establishes unified AML monitoring system ∧ improves suspicious transaction reporting with public security → para. 2 satisfied. | `art18_unified_system_iff`, `art18_unified_system_negated_iff`, `art18_unified_system_edges` |
| Article 18 para. 3 (risk-based preventive measures) | Bank/non-bank payment institution ∧ identifies abnormal/suspicious transactions ∧ takes necessary measures by risk → para. 3 satisfied. | `art18_preventive_measures_iff`, `art18_preventive_measures_negated_iff`, `art18_preventive_measures_edges` |
| Article 18 para. 4 (information collection and use limits) | Bank/non-bank payment institution ∧ collects necessary information under para. 1 ∧ no other use without customer authorization → para. 4 satisfied. | `art18_information_use_iff`, `art18_information_use_negated_iff`, `art18_information_use_edges` |

**Outside this module.** The assessment of “monitoring mechanism”, “unified AML monitoring system”, “suspicious transaction reporting”, “necessary preventive measures”, “necessary transaction/location information” and “customer authorization” — all determined by external norms or facts.

**Scope note.** All four paragraphs of Article 18 are three-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.BankMonitoring`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.BankMonitoring.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第018条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-bank-monitoring.json`](../../../../data/semantic_coverage/anti-telecom-fraud-bank-monitoring.json).

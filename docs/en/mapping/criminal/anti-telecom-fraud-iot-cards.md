## Anti-Telecom Fraud Law Art. 12: IoT card risk assessment, registration, resale transmission and monitoring

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 12: telecom operators shall establish IoT card user risk assessment systems, not sell where assessment fails, strictly register user identity, and adopt technical measures limiting functions, scenarios and devices. Unit users reselling devices carrying IoT cards shall verify and register identity and transmit sales, stock and real-name information to the home operator. Operators shall establish monitoring mechanisms and take disposal measures for abnormal usage.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.IoTCards`, namespace `CnLaw.Semantics.AntiTelecomFraud.IoTCards`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 12 para. 1 (risk assessment and registration controls) | Telecom operator ∧ establishes risk assessment system ∧ no sale when failed ∧ strictly registers identity ∧ technical limits → para. 1 satisfied. | `art12_iot_risk_assessment_iff`, `art12_iot_risk_assessment_negated_iff`, `art12_iot_risk_assessment_edges` |
| Article 12 para. 2 (unit-user resale) | Unit user ∧ purchases and resells devices with IoT cards ∧ verifies/registers identity ∧ transmits sales/stock/real-name info to home operator → para. 2 satisfied. | `art12_iot_resale_iff`, `art12_iot_resale_negated_iff`, `art12_iot_resale_edges` |
| Article 12 para. 3 (monitoring and abnormal disposal) | Telecom operator ∧ establishes monitoring mechanism ∧ abnormal usage ∧ takes suspension/re-verification/contractual measures → para. 3 satisfied. | `art12_iot_monitoring_iff`, `art12_iot_monitoring_negated_iff`, `art12_iot_monitoring_edges` |

**Outside this module.** The assessment of “risk assessment system”, “assessment failed”, “effective technical measures”, “abnormal usage” and “contractually agreed measures” — all determined by external norms or facts.

**Scope note.** The three paragraphs of Article 12 are five-, four- and four-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.IoTCards`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.IoTCards.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第012条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-iot-cards.json`](../../../../data/semantic_coverage/anti-telecom-fraud-iot-cards.json).

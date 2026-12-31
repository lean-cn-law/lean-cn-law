## Anti-Telecom Fraud Law Art. 10: phone card limits, abnormal applications and verification mechanisms

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 10: phone cards shall not exceed the quantity limit under State regulations. For abnormal card applications, telecom operators may strengthen verification or refuse. The State Council telecom authority establishes card quantity verification and risk information sharing mechanisms and provides a convenient query channel.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.PhoneCardLimits`, namespace `CnLaw.Semantics.AntiTelecomFraud.PhoneCardLimits`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 10 para. 1 (quantity limit) | Does not exceed the quantity limit under State regulations → para. 1 satisfied; exceeding → not satisfied. | `art10_quantity_limit_iff`, `art10_quantity_limit_negated_iff`, `art10_quantity_limit_edges` |
| Article 10 para. 2 (abnormal card application) | Telecom operator ∧ identified abnormal application ∧ strengthens verification or refuses → authority satisfied. | `art10_abnormal_card_handling_iff`, `art10_abnormal_card_handling_negated_iff`, `art10_abnormal_card_handling_edges` |
| Article 10 para. 3 (mechanisms) | State Council telecom authority ∧ establishes quantity verification and risk sharing mechanisms ∧ provides convenient query channel → para. 3 satisfied. | `art10_mechanisms_iff`, `art10_mechanisms_negated_iff`, `art10_mechanisms_edges` |

**Outside this module.** The assessment of “quantity limit under State regulations”, “abnormal card application”, “specific identification measures” and “verification and risk sharing mechanisms” — all determined by external norms or facts.

**Scope note.** Para. 1 of Article 10 is a negative-element model; paras. 2 and 3 are conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PhoneCardLimits`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PhoneCardLimits.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第010条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-phone-card-limits.json`](../../../../data/semantic_coverage/anti-telecom-fraud-phone-card-limits.json).

## Anti-Telecom Fraud Law Art. 19: complete and accurate transmission of transaction information

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 19: banks and non-bank payment institutions shall, according to State regulations, completely and accurately transmit transaction information such as merchant names, payer/payee names and account numbers, and ensure the authenticity and integrity of transaction information and consistency throughout the payment flow.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.TransactionInfo`, namespace `CnLaw.Semantics.AntiTelecomFraud.TransactionInfo`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 19 (complete and accurate transaction information transmission) | Bank/non-bank payment institution ∧ transmits transaction info completely and accurately under State regulations ∧ ensures authenticity, integrity and consistency throughout payment flow → Article 19 satisfied. | `art19_transaction_info_iff`, `art19_transaction_info_negated_iff`, `art19_transaction_info_edges` |

**Outside this module.** The assessment of “State regulations”, “merchant names, payer/payee names and account numbers”, and “consistency throughout the payment flow” — all determined by external norms or facts.

**Scope note.** Article 19 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.TransactionInfo`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.TransactionInfo.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第019条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-transaction-info.json`](../../../../data/semantic_coverage/anti-telecom-fraud-transaction-info.json).

## Anti-Telecom Fraud Law Art. 22: re-verification of abnormal internet accounts and disposal of associated accounts

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 22: internet service providers shall re-verify abnormal accounts identified through monitoring and take disposal measures under State regulations. On request of public security or telecom authorities, providers shall verify internet accounts associated with fraud-related cards and take risk-based disposal measures.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetAccounts`, namespace `CnLaw.Semantics.AntiTelecomFraud.InternetAccounts`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 22 para. 1 (abnormal account re-verification) | Internet service provider ∧ identified abnormal accounts ∧ re-verifies ∧ takes disposal measures under State regulations → para. 1 satisfied. | `art22_abnormal_account_reverification_iff`, `art22_abnormal_account_reverification_negated_iff`, `art22_abnormal_account_reverification_edges` |
| Article 22 para. 2 (associated account verification and disposal) | Internet service provider ∧ on public security/telecom authority request ∧ verifies associated accounts ∧ risk-based measures → para. 2 satisfied. | `art22_associated_account_verification_iff`, `art22_associated_account_verification_negated_iff`, `art22_associated_account_verification_edges` |

**Outside this module.** The assessment of “abnormal accounts”, “State regulations”, “public security/telecom authority request”, “associated internet accounts” and “risk circumstances” — all determined by external norms or facts.

**Scope note.** Both paragraphs of Article 22 are four-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetAccounts`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetAccounts.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第022条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-internet-accounts.json`](../../../../data/semantic_coverage/anti-telecom-fraud-internet-accounts.json).

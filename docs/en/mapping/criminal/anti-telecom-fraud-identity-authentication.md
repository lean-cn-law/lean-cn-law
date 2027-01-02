## Anti-Telecom Fraud Law Art. 33: national network identity authentication public service and re-verification of abnormal accounts

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 33: the State promotes the construction of the national network identity authentication public service and supports voluntary use; listed operators and institutions may re-verify user identity through the service for abnormal cards, bank accounts, payment accounts and internet accounts.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.IdentityAuthentication`, namespace `CnLaw.Semantics.AntiTelecomFraud.IdentityAuthentication`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 33 sentence 1 (public service construction) | State promotes network identity authentication public service ∧ supports voluntary use → sentence satisfied. | `art33_public_service_construction_iff`, `art33_public_service_construction_negated_iff`, `art33_public_service_construction_edges` |
| Article 33 sentence 2 (re-verification via service) | Listed operator/institution ∧ abnormal cards/accounts ∧ re-verifies via national service → authority satisfied. | `art33_reverification_via_public_service_iff`, `art33_reverification_via_public_service_negated_iff`, `art33_reverification_via_public_service_edges` |

**Outside this module.** The assessment of “national network identity authentication public service”, “voluntary use” and “abnormal cards, accounts and internet accounts” — all determined by external norms or facts.

**Scope note.** The two sentences of Article 33 are two- and three-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.IdentityAuthentication`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.IdentityAuthentication.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第033条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-identity-authentication.json`](../../../../data/semantic_coverage/anti-telecom-fraud-identity-authentication.json).

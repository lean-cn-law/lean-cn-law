## Anti-Telecom Fraud Law Art. 31: prohibition of illegal card/account trading, credit restrictions and appeals

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 31: no unit or individual may illegally buy, sell, rent or lend phone cards, IoT cards, telecom lines, SMS ports, bank accounts, payment accounts, internet accounts, etc., provide real-name verification help, or impersonate others or fabricate agency relationships to open such cards/accounts. Persons identified by prefecture-level or above public security organs may be recorded in credit records and subject to restrictive measures; objections may be appealed, and departments shall establish appeal channels, credit repair and remedy systems.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.CardAccountRestrictions`, namespace `CnLaw.Semantics.AntiTelecomFraud.CardAccountRestrictions`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 31 para. 1 (prohibited acts) | Any unit/individual ∧ (illegal card/account trading ∨ real-name help ∨ impersonation/fictitious agency) → prohibition satisfied. | `art31_prohibited_card_account_acts_iff`, `art31_prohibited_card_account_acts_negated_iff`, `art31_prohibited_card_account_acts_edges` |
| Article 31 para. 2 sentence 1 (credit record and restrictive measures) | Identified by prefecture+ public security ∧ committed para. 1 act or punished for fraud-related crime ∧ credit record and restrictions → sentence satisfied. | `art31_credit_record_and_measures_iff`, `art31_credit_record_and_measures_negated_iff`, `art31_credit_record_and_measures_edges` |
| Article 31 para. 2 sentence 2 (appeal and remedies) | Objection to identification/measures ∧ files appeal ∧ appeal channels, credit repair and remedies established → sentence satisfied. | `art31_appeal_and_remedies_iff`, `art31_appeal_and_remedies_negated_iff`, `art31_appeal_and_remedies_edges` |

**Outside this module.** The assessment of the listed concepts — all determined by external norms or facts.

**Scope note.** Para. 1 is a three-way disjunctive prohibition; the two sentences of para. 2 are three-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.CardAccountRestrictions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.CardAccountRestrictions.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第031条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-card-account-restrictions.json`](../../../../data/semantic_coverage/anti-telecom-fraud-card-account-restrictions.json).

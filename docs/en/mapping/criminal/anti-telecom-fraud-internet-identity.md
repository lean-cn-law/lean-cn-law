## Anti-Telecom Fraud Law Art. 21: real identity requirements for internet services and prohibition of service without identity

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 21: when telecom operators and internet service providers provide the listed services, they shall require users to provide real identity information according to law when signing agreements or confirming services; where users do not provide real identity information, services shall not be provided. Listed services: internet access; network proxy/address translation; domain registration, server hosting, space rental, cloud services and CDN; information/software publishing, instant messaging, online transactions, online games, live streaming publishing and advertising promotion.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetIdentity`, namespace `CnLaw.Semantics.AntiTelecomFraud.InternetIdentity`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 21 para. 1 (real identity requirement) | Telecom operator/internet service provider ∧ provides listed services ∧ requires real identity info when signing/confirming → para. 1 satisfied. | `art21_real_identity_requirement_iff`, `art21_real_identity_requirement_negated_iff`, `art21_real_identity_requirement_edges` |
| Article 21 para. 1 sentence 2 (no service without identity) | User does not provide real identity info ∧ no service provided → prohibition satisfied. | `art21_no_service_without_identity_iff`, `art21_no_service_without_identity_negated_iff`, `art21_no_service_without_identity_edges` |
| Article 21 categories (1)–(4) | Any of categories (1)–(4) established → listed service. | `art21_service_categories_iff`, `art21_service_categories_negated_iff`, `art21_service_categories_edges` |

**Outside this module.** The assessment of the listed services and “real identity information” — all determined by external norms or facts.

**Scope note.** The requirement and prohibition are conjunctions; categories (1)–(4) are a disjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetIdentity`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetIdentity.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第021条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-internet-identity.json`](../../../../data/semantic_coverage/anti-telecom-fraud-internet-identity.json).

## Anti-Telecom Fraud Law Art. 24: verification and log traceability for domain resolution, jump and link conversion services

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 24: providers of domain resolution, domain jump or URL link conversion services shall, according to State regulations, verify the authenticity and accuracy of domain registration/resolution information and IP addresses, standardize domain jumps, record and retain service logs, and support traceability of resolution, jump and conversion records.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.DomainServices`, namespace `CnLaw.Semantics.AntiTelecomFraud.DomainServices`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 24 (domain service verification and log traceability) | Provides domain resolution/jump/link conversion services ∧ verifies accuracy ∧ standardizes domain jumps ∧ records logs ∧ supports traceability → Article 24 satisfied. | `art24_domain_services_iff`, `art24_domain_services_negated_iff`, `art24_domain_services_edges` |

**Outside this module.** The assessment of the listed domain services, “State regulations”, “log information” and “traceability” — all determined by external norms or facts.

**Scope note.** Article 24 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.DomainServices`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.DomainServices.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第024条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-domain-services.json`](../../../../data/semantic_coverage/anti-telecom-fraud-domain-services.json).

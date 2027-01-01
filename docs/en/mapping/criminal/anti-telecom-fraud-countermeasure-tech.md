## Anti-Telecom Fraud Law Art. 32: countermeasure technology support, coordinated construction and notice/appeal

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 32: the State supports countermeasure technology R&D; listed departments coordinate industry countermeasure construction, sample data sharing, cross-verification and monitoring/blocking/disposal mechanisms; before taking restrictive measures, reasons, remedies and required materials shall be informed, appeals may be filed, and measures shall be lifted immediately upon passing verification.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.CountermeasureTech`, namespace `CnLaw.Semantics.AntiTelecomFraud.CountermeasureTech`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 32 para. 1 (support for countermeasure technology) | State supports development of countermeasure tech ∧ used for monitoring, blocking and disposal → para. 1 satisfied. | `art32_countermeasure_tech_support_iff`, `art32_countermeasure_tech_support_negated_iff`, `art32_countermeasure_tech_support_edges` |
| Article 32 para. 2 (coordinated countermeasure construction) | Listed departments ∧ coordinate industry countermeasure construction ∧ sample sharing ∧ cross-verification ∧ monitoring/blocking/disposal mechanism → para. 2 satisfied. | `art32_countermeasure_construction_iff`, `art32_countermeasure_construction_negated_iff`, `art32_countermeasure_construction_edges` |
| Article 32 para. 3 (notice, appeal and immediate lifting) | Takes restrictive measures ∧ informs reasons/remedies/materials ∧ establishes appeal channel and handles timely ∧ lifts immediately after verification → para. 3 satisfied. | `art32_notice_and_appeal_iff`, `art32_notice_and_appeal_negated_iff`, `art32_notice_and_appeal_edges` |

**Outside this module.** The assessment of “countermeasure technology”, “countermeasure construction”, “sample data sharing”, “cross-verification”, “appeal channel” and “passing verification” — all determined by external norms or facts.

**Scope note.** The three paragraphs of Article 32 are two-, five- and four-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.CountermeasureTech`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.CountermeasureTech.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第032条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-countermeasure-tech.json`](../../../../data/semantic_coverage/anti-telecom-fraud-countermeasure-tech.json).

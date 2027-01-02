## Anti-Telecom Fraud Law Art. 30: operator publicity and warnings, media education and reporting

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 30: listed operators and institutions shall publicize anti-fraud messaging to staff and users, give tips in business activities, timely remind users of new fraud means, and warn of legal liability for illegally buying, renting or lending cards/accounts. Media and information service units shall provide targeted anti-fraud education to society. Any unit or individual may report fraud; departments shall handle promptly according to law and reward and protect whistleblowers providing effective information.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicityReporting`, namespace `CnLaw.Semantics.AntiTelecomFraud.PublicityReporting`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 30 para. 1 (operator publicity and warnings) | Listed operator/institution ∧ publicity for staff/users ∧ tips in business ∧ timely new-means reminder ∧ legal liability warning → para. 1 satisfied. | `art30_operator_publicity_iff`, `art30_operator_publicity_negated_iff`, `art30_operator_publicity_edges` |
| Article 30 para. 2 (media education) | Media/information service units ∧ targeted anti-fraud education for society → para. 2 satisfied. | `art30_media_education_iff`, `art30_media_education_negated_iff`, `art30_media_education_edges` |
| Article 30 para. 3 (reporting, handling, reward and protection) | Any unit/individual ∧ reports fraud ∧ departments handle timely ∧ reward and protect effective whistleblowers → para. 3 satisfied. | `art30_reporting_iff`, `art30_reporting_negated_iff`, `art30_reporting_edges` |

**Outside this module.** The assessment of the listed concepts — all determined by external norms or facts.

**Scope note.** The three paragraphs of Article 30 are five-, two- and four-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicityReporting`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicityReporting.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第030条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-publicity-reporting.json`](../../../../data/semantic_coverage/anti-telecom-fraud-publicity-reporting.json).

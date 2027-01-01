## Anti-Telecom Fraud Law Art. 25: prohibition of support/help for fraud and operators' monitoring duties

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 25: no unit or individual may provide listed support/help for others' telecom fraud (selling/providing personal information; helping money laundering through virtual currency; other support/help). Telecom operators and internet service providers shall perform reasonable duty of care under State regulations and monitor, identify and dispose of fraud support activities using listed businesses (network resources; network promotion; network technology/products; payment settlement).

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.SupportHelp`, namespace `CnLaw.Semantics.AntiTelecomFraud.SupportHelp`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 25 para. 1 (prohibited support/help) | Any unit/individual ∧ provides support/help to others' fraud ∧ within listed categories → prohibition satisfied. | `art25_prohibited_support_iff`, `art25_prohibited_support_negated_iff`, `art25_prohibited_support_edges` |
| Article 25 para. 1 categories (1)–(3) | Selling/providing personal info ∨ helping virtual currency money laundering ∨ other support/help → listed support/help. | `art25_support_categories_iff`, `art25_support_categories_negated_iff`, `art25_support_categories_edges` |
| Article 25 para. 2 (reasonable care and monitoring) | Telecom/internet provider ∧ reasonable duty of care under State regulations ∧ monitors/identifies/disposes fraud support activities ∧ business within categories → para. 2 satisfied. | `art25_reasonable_care_iff`, `art25_reasonable_care_negated_iff`, `art25_reasonable_care_edges` |
| Article 25 para. 2 categories (1)–(4) | Network resources ∨ network promotion ∨ network technology/products ∨ payment settlement → listed business. | `art25_covered_business_categories_iff`, `art25_covered_business_categories_negated_iff`, `art25_covered_business_categories_edges` |

**Outside this module.** The assessment of the listed support/help categories and business categories — all determined by external norms or facts.

**Scope note.** The prohibition and operator duties are conjunctions; categories (1)–(3) and (1)–(4) are disjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.SupportHelp`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.SupportHelp.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第025条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-support-help.json`](../../../../data/semantic_coverage/anti-telecom-fraud-support-help.json).

## Anti-Telecom Fraud Law Art. 49: application of related laws

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 49: for management and liability systems relating to anti-telecom fraud work that are not provided for in this Law, the Cybersecurity Law, the Personal Information Protection Law, the Anti-Money Laundering Law and other relevant laws apply.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.RelatedLaws`, namespace `CnLaw.Semantics.AntiTelecomFraud.RelatedLaws`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 49 (related laws) | Management and liability system concerning anti-telecom fraud work ∧ not provided by this Law ∧ related laws apply → Article 49 satisfied. | `art49_related_laws_iff`, `art49_related_laws_negated_iff`, `art49_related_laws_edges` |

**Outside this module.** The assessment of “management and liability systems relating to anti-telecom fraud work”, “not provided by this Law” and “related laws” — all determined by external norms or facts.

**Scope note.** Article 49 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.RelatedLaws`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.RelatedLaws.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第049条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-related-laws.json`](../../../../data/semantic_coverage/anti-telecom-fraud-related-laws.json).

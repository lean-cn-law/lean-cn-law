## Anti-Telecom Fraud Law Art. 47: public interest litigation by the People's Procuratorate

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 47: where the People's Procuratorate, in performing its anti-telecom fraud duties, finds conduct harming national interests and public interests, it may file public interest litigation with the People's Court according to law.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicInterestLitigation`, namespace `CnLaw.Semantics.AntiTelecomFraud.PublicInterestLitigation`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 47 (public interest litigation) | People's Procuratorate ∧ performing anti-telecom fraud duties ∧ conduct harming state or public interest ∧ may lawfully file public interest litigation → Article 47 satisfied. | `art47_public_interest_litigation_iff`, `art47_public_interest_litigation_negated_iff`, `art47_public_interest_litigation_edges` |

**Outside this module.** The assessment of “People's Procuratorate”, “performing anti-telecom fraud duties”, “harming national and public interests” and “lawfully filing public interest litigation” — all determined by external norms or facts.

**Scope note.** Article 47 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicInterestLitigation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicInterestLitigation.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第047条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-public-interest-litigation.json`](../../../../data/semantic_coverage/anti-telecom-fraud-public-interest-litigation.json).

## Anti-Telecom Fraud Law Art. 4: basic principles

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 4: anti-telecom fraud work shall be people-centered and coordinate development and security; adhere to systemic thinking, the rule of law, source governance and comprehensive governance; adhere to joint management, mass prevention, full implementation of prevention and control measures and public education; adhere to precise prevention and protect normal production, business and public convenience.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.Principles`, namespace `CnLaw.Semantics.AntiTelecomFraud.Principles`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 4 (basic principles) | People-centered ∧ systemic/rule-of-law/source/comprehensive governance ∧ joint management/mass prevention/measures/public education ∧ precise prevention/safeguard production and convenience → principles satisfied. | `art4_principles_iff`, `art4_principles_negated_iff`, `art4_principles_edges` |

**Outside this module.** The specific content and measurement standards of the principles — all determined by external norms or facts.

**Scope note.** Article 4 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Principles`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Principles.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第004条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-principles.json`](../../../../data/semantic_coverage/anti-telecom-fraud-principles.json).

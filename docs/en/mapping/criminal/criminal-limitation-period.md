## Criminal Law Art. 87: limitation period for prosecution

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 87: no prosecution after the following periods: (1) where the maximum statutory punishment is fixed-term imprisonment of less than five years, five years; (2) five years or more but less than ten years, ten years; (3) ten years or more, fifteen years; (4) life imprisonment or death, twenty years. If prosecution is deemed necessary after twenty years, it shall be submitted to the Supreme People's Procuratorate for approval. Article 45 supports the month range of the maximum statutory fixed term.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.LimitationPeriodCrime` · namespace `CnLaw.Semantics.CriminalLimitationPeriod`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 87 items 1–3 (max statutory punishment is fixed-term) | With max statutory term between 6 and 180 months: <60 → 5 years; 60–119 → 10 years; 120–180 → 15 years. | `art87_fixed_term_limitation_iff`, `art87_fixed_term_limitation_negated_iff`, `art87_fixed_term_limitation_edges` |
| Article 87 item 4 (max statutory punishment is life imprisonment or death) | Limitation period is 20 years; submission to the Supreme People's Procuratorate for approval after twenty years is not modeled. | `art87_life_or_death_limitation_iff`, `art87_life_or_death_limitation_negated_iff`, `art87_life_or_death_limitation_edges` |

**Outside this module.** Determining the “maximum statutory punishment”, computing the elapsed years, approval of prosecution, Article 88 extension and Article 89 commencement and interruption — all determined by external norms or facts.

**Scope note.** Article 87 items 1–3 divide the maximum statutory fixed term in months into <60, 60–119 and 120–180, corresponding to 5, 10 and 15 years; item 4 assigns 20 years to life imprisonment or death. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LimitationPeriodCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LimitationPeriodCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第087条.md` and `第045条.md`; national coverage entries are in [`data/semantic_coverage/criminal-limitation-period.json`](../../../../data/semantic_coverage/criminal-limitation-period.json).

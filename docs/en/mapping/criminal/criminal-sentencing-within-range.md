## Criminal Law Art. 62: aggravating or mitigating punishment within the statutory range

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 62: where an offender has circumstances for heavier or lighter punishment provided in this Law, the punishment shall be imposed within the limits of the statutory penalty.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.SentencingWithinRangeCrime` · namespace `CnLaw.Semantics.CriminalSentencingWithinRange`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 62 (within statutory range) | Has statutory aggravating or mitigating circumstances ∧ punished within the limits of the statutory penalty → Article 62 requirement satisfied. | `art62_sentencing_within_range_iff`, `art62_sentencing_within_range_negated_iff`, `art62_sentencing_within_range_edges` |

**Outside this module.** The scope of “circumstances for heavier or lighter punishment provided in this Law” and the specific limits of the “statutory penalty”; Article 63 (mitigated punishment) and Article 61 (basis for sentencing) — all determined by external norms or facts.

**Scope note.** The requirement of Article 62 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SentencingWithinRangeCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SentencingWithinRangeCrime.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第062条.md`; national coverage entries are in [`data/semantic_coverage/criminal-sentencing-within-range.json`](../../../../data/semantic_coverage/criminal-sentencing-within-range.json).

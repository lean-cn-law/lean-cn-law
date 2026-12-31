## Criminal Law Art. 5: proportionality of crime, responsibility and punishment

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 5: the severity of punishment shall be commensurate with the crime committed by the offender and the criminal responsibility borne by the offender.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ProportionalityCrime` · namespace `CnLaw.Semantics.CriminalProportionality`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 5 (proportionality of punishment) | Severity of punishment matches the crime committed ∧ matches the criminal responsibility borne → Article 5 requirement satisfied. | `art5_proportionality_iff`, `art5_proportionality_negated_iff`, `art5_proportionality_edges` |

**Outside this module.** The assessment of “the crime committed” and “the criminal responsibility borne”, sentencing discretion, the basis for sentencing under Article 61 and statutory penalties of specific offences — all determined by external norms or facts.

**Scope note.** The proportionality requirement of Article 5 is a two-way conjunction (crime committed and criminal responsibility borne). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProportionalityCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ProportionalityCrime.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第005条.md`; national coverage entries are in [`data/semantic_coverage/criminal-proportionality.json`](../../../../data/semantic_coverage/criminal-proportionality.json).

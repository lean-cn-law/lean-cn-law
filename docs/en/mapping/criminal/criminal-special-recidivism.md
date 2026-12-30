## Criminal Law Art. 66: special recidivism

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 66: offenders of crimes endangering national security, terrorist activities, or organized crimes of a gangland nature who, after the punishment has been completely executed or pardoned, commit again at any time any crime of the above categories, are all treated as recidivists.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.SpecialRecidivismCrime` · namespace `CnLaw.Semantics.CriminalSpecialRecidivism`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 66 (special recidivism) | Prior crime in the listed categories ∧ after punishment completed or pardoned ∧ commits again at any time any listed category crime → treated as recidivist. | `art66_special_recidivism_iff`, `art66_special_recidivism_negated_iff`, `art66_special_recidivism_edges` |

**Outside this module.** The assessment of “crimes endangering national security, terrorist activities, organized crimes of a gangland nature”, “punishment completed or pardoned” and “commits again any listed category crime”; Article 65 general recidivism, Article 67 surrender, Article 68 meritorious service; combined punishment and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 66 are a three-way conjunction; “at any time” means this article imposes no time limit (unlike the five-year limit of Article 65 general recidivism). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SpecialRecidivismCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SpecialRecidivismCrime.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第066条.md`; national coverage entries are in [`data/semantic_coverage/criminal-special-recidivism.json`](../../../../data/semantic_coverage/criminal-special-recidivism.json).

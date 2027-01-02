## Criminal Law Art. 39: rules to be observed during public surveillance

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 39: an offender sentenced to public surveillance shall, during execution, observe the following rules: (1) observe laws and administrative regulations and accept supervision; (2) without approval of the executing authority, not exercise the rights of freedom of speech, publication, assembly, association, procession and demonstration; (3) report his activities according to the rules of the executing authority; (4) observe the rules of the executing authority on visiting; (5) obtain approval of the executing authority before leaving the city or county of residence or changing residence. Offenders sentenced to public surveillance shall receive equal pay for equal work in labor.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceDutiesCrime` · namespace `CnLaw.Semantics.CriminalPublicSurveillanceDuties`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 39 (five duties during public surveillance) | Simultaneously observes rules (1)–(5) → Article 39 requirement satisfied. | `art39_duties_iff`, `art39_duties_negated_iff`, `art39_duties_edges` |

**Outside this module.** The assessment of “observe laws and administrative regulations and accept supervision”, “not exercise freedoms without approval”, “report activities”, “rules on visiting” and “obtain approval before leaving or changing residence”; equal pay for equal work (second sentence); the specific executing authority; consequences of violation and the Article 38 public surveillance term — all determined by external norms or facts.

**Scope note.** The five duties of Article 39 form a conjunction (five elements). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceDutiesCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceDutiesCrime.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第039条.md`; national coverage entries are in [`data/semantic_coverage/criminal-public-surveillance-duties.json`](../../../../data/semantic_coverage/criminal-public-surveillance-duties.json).

## Criminal Law Art. 75: rules to be observed during probation

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 75: an offender placed on probation shall observe the following rules: (1) observe laws and administrative regulations and accept supervision; (2) report his activities according to the rules of the supervising authority; (3) observe the rules of the supervising authority on visiting; (4) obtain approval from the supervising authority before leaving the city or county of residence or changing residence.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ProbationConductRulesCrime` · namespace `CnLaw.Semantics.CriminalProbationConductRules`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 75 (probation conduct rules) | Simultaneously observes rules (1)–(4) → Article 75 requirement satisfied. | `art75_conduct_rules_iff`, `art75_conduct_rules_negated_iff`, `art75_conduct_rules_edges` |

**Outside this module.** The assessment of “observe laws and administrative regulations and accept supervision”, “report activities according to the rules of the supervising authority”, “rules on visiting” and “obtain approval before leaving or changing residence”; consequences of violation (Article 77 para. 2 revocation) — all determined by external norms or facts.

**Scope note.** The four rules of Article 75 form a conjunction (four elements). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationConductRulesCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationConductRulesCrime.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第075条.md`; national coverage entries are in [`data/semantic_coverage/criminal-probation-conduct-rules.json`](../../../../data/semantic_coverage/criminal-probation-conduct-rules.json).

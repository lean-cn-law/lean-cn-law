## Criminal Law Art. 95: definition of serious injury

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 95: “serious injury” as used in this Law means: (1) injury causing disability of a limb or disfigurement; (2) injury causing loss of hearing, sight or the function of any other organ; (3) other injury causing major harm to personal health.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.SeriousInjuryDefinitionCrime` · namespace `CnLaw.Semantics.CriminalSeriousInjuryDefinition`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 95 (serious injury) | Belongs to disability of a limb or disfigurement, loss of hearing, sight or other organ function, or other major harm to personal health → serious injury. | `art95_serious_injury_iff`, `art95_serious_injury_negated_iff`, `art95_serious_injury_edges` |

**Outside this module.** The assessment of “disability of a limb or disfigurement”, “loss of hearing, sight or other organ function” and “other major harm to personal health”; application of forensic injury assessment standards — all determined by external norms or facts.

**Scope note.** Article 95 serious injury is a three-way alternative (or). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SeriousInjuryDefinitionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SeriousInjuryDefinitionCrime.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第095条.md`; national coverage entries are in [`data/semantic_coverage/criminal-serious-injury-definition.json`](../../../../data/semantic_coverage/criminal-serious-injury-definition.json).

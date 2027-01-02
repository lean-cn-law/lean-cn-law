## Criminal Law Art. 79: procedure for commutation of punishment

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 79: for commutation of punishment of an offender, the executing authority shall submit a written recommendation for commutation to an intermediate people's court or above. The people's court shall form a collegial panel to hear the case and, where it is confirmed that there are facts of true repentance or meritorious service, rule to commute the punishment. Punishment shall not be commuted without legal procedure.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.CommutationProcedureCrime` · namespace `CnLaw.Semantics.CriminalCommutationProcedure`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 79 (recommendation, collegial panel and ruling) | Executing authority submits recommendation to court at intermediate level or above ∧ court forms collegial panel ∧ repentance or meritorious service confirmed → shall rule to commute. | `art79_commutation_procedure_iff`, `art79_commutation_procedure_negated_iff`, `art79_commutation_procedure_edges` |
| Article 79 (no commutation without legal procedure) | Legal procedure followed → requirement satisfied; not followed → not satisfied. | `art79_legal_procedure_requirement_iff`, `art79_legal_procedure_requirement_negated_iff`, `art79_legal_procedure_requirement_edges` |

**Outside this module.** The assessment of “executing authority”, “intermediate people's court or above”, “facts of true repentance or meritorious service” and “legal procedure”; the conditions and limits of commutation under Article 78 — all determined by external norms or facts.

**Scope note.** The procedure requirement of Article 79 is a three-way conjunction; the legal-procedure requirement is a single-condition rule. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CommutationProcedureCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CommutationProcedureCrime.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第079条.md`; national coverage entries are in [`data/semantic_coverage/criminal-commutation-procedure.json`](../../../../data/semantic_coverage/criminal-commutation-procedure.json).

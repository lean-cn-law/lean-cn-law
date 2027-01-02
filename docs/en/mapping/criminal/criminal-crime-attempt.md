## Criminal Law Art. 23: attempt of a crime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 23: a crime that has been commenced but fails to succeed because of reasons independent of the offender's will is an attempt. For an attempted offender, punishment may be given more leniently or mitigated by reference to an accomplished crime.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.CrimeAttemptCrime` · namespace `CnLaw.Semantics.CriminalCrimeAttempt`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 23 para. 1 (elements) | Has commenced committing the crime ∧ does not succeed ∧ fails due to reasons outside the offender's will → attempt established. | `art23_attempt_iff`, `art23_attempt_negated_iff`, `art23_attempt_edges` |

**Outside this module.** The assessment of “has commenced committing the crime”, “does not succeed” and “reasons outside the offender's will”; the para. 2 leniency (more lenient punishment or mitigation by reference to an accomplished crime); the boundary with preparation and desistance — all determined by external norms or facts.

**Scope note.** The elements of Article 23 para. 1 are a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CrimeAttemptCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CrimeAttemptCrime.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第023条.md`; national coverage entries are in [`data/semantic_coverage/criminal-crime-attempt.json`](../../../../data/semantic_coverage/criminal-crime-attempt.json).

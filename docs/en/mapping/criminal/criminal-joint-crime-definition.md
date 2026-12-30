## Criminal Law Art. 25: joint crime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 25: a joint crime is an intentional crime committed by two or more persons jointly. Where two or more persons commit a crime through joint negligence, it is not treated as a joint crime; those who should bear criminal responsibility are punished respectively according to the crimes they committed.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.JointCrimeDefinitionCrime` · namespace `CnLaw.Semantics.CriminalJointCrimeDefinition`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 25 para. 1 (joint crime) | Two or more persons ∧ joint intentional crime → joint crime established. | `art25_joint_crime_iff`, `art25_joint_crime_negated_iff`, `art25_joint_crime_edges` |
| Article 25 para. 2 (exclusion of joint negligence) | Two or more persons ∧ joint negligent crime → not treated as a joint crime. | `art25_joint_negligent_exclusion_iff`, `art25_joint_negligent_exclusion_negated_iff`, `art25_joint_negligent_exclusion_edges` |

**Outside this module.** The assessment of “two or more persons”, “joint intentional crime”, “joint negligent crime” and “should bear criminal responsibility”; classification of joint offenders (principal, accessory, coerced accomplice, instigator) and the punishment principles in Articles 26–29; sentencing discretion for “punished respectively according to the crimes they committed” — all determined by external norms or facts.

**Scope note.** Paragraph 1 joint crime is “two or more persons ∧ joint intentional crime”; paragraph 2 provides that joint negligent crime by two or more persons is not treated as a joint crime. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.JointCrimeDefinitionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/JointCrimeDefinitionCrime.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第025条.md`; national coverage entries are in [`data/semantic_coverage/criminal-joint-crime-definition.json`](../../../../data/semantic_coverage/criminal-joint-crime-definition.json).

## Criminal Law Art. 15: negligent crime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 15: where a person should have foreseen that his act might cause harmful social consequences, but fails to foresee them due to negligence, or has foreseen them but believes they can be avoided, and the consequences occur, it is a negligent crime. A negligent crime bears criminal responsibility only where the law provides.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.NegligentCrime` · namespace `CnLaw.Semantics.CriminalNegligentCrime`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 15 para. 1 (definition) | Should have foreseen that the act might cause harmful social consequence ∧ (fails to foresee due to negligence or foresees but believes it can be avoided) ∧ the result occurs → negligent crime. | `art15_negligent_crime_definition_iff`, `art15_negligent_crime_definition_negated_iff`, `art15_negligent_crime_definition_edges` |
| Article 15 para. 2 (liability only where law provides) | Negligent crime ∧ law provides → only then bears criminal responsibility. | `art15_negligent_crime_liability_iff`, `art15_negligent_crime_liability_negated_iff`, `art15_negligent_crime_liability_edges` |

**Outside this module.** The assessment of “should have foreseen”, “fails to foresee due to negligence”, “believes it can be avoided”, “harmful social consequence” and “the law provides”; the elements of specific offences — all determined by external norms or facts.

**Scope note.** The para. 1 definition is the conjunction of “should have foreseen ∧ (negligent inadvertence or overconfidence) ∧ result occurs” (with a disjunction); para. 2 is the conjunction “negligent crime ∧ law provides”. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.NegligentCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.NegligentCrime.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第015条.md`; national coverage entries are in [`data/semantic_coverage/criminal-negligent-crime.json`](../../../../data/semantic_coverage/criminal-negligent-crime.json).

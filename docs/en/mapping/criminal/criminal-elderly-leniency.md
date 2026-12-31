## Criminal Law Art. 17-1: leniency for persons aged 75 or over

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 17-1: where a person who has reached the age of seventy-five commits an intentional crime, the person may be given a lighter or mitigated punishment; where the person commits a negligent crime, the person shall be given a lighter or mitigated punishment.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ElderlyLeniencyCrime` · namespace `CnLaw.Semantics.CriminalElderlyLeniency`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 17-1 (intentional crime) | Commits intentional crime ∧ aged 75 or over (age ≥ 75) → may be given lighter or mitigated punishment. | `art17_1_intentional_crime_iff`, `art17_1_intentional_crime_negated_iff`, `art17_1_intentional_crime_edges` |
| Article 17-1 (negligent crime) | Commits negligent crime ∧ aged 75 or over (age ≥ 75) → shall be given lighter or mitigated punishment. | `art17_1_negligent_crime_iff`, `art17_1_negligent_crime_negated_iff`, `art17_1_negligent_crime_edges` |

**Outside this module.** The specific discretion of “lighter or mitigated punishment” and the assessment of intentional or negligent crime are determined by external norms or facts.

**Scope note.** Article 17-1 checks the leniency consequence by the conjunction of age (age ≥ 75) and intentional/negligent crime (discretionary “may” for intentional, mandatory “shall” for negligent). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ElderlyLeniencyCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ElderlyLeniencyCrime.lean --check-downstream` (23 candidates: 23 valid, 0 invalid; killed 23/23, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第017条之一.md`; national coverage entries are in [`data/semantic_coverage/criminal-elderly-leniency.json`](../../../../data/semantic_coverage/criminal-elderly-leniency.json).

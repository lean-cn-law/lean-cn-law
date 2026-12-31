## Criminal Law Art. 22: preparation for a crime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 22: preparing tools or creating conditions for the purpose of committing a crime is preparation for a crime. For a preparer, punishment may be given more leniently, mitigated or exempted by reference to an accomplished crime.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.CrimePreparationCrime` · namespace `CnLaw.Semantics.CriminalCrimePreparation`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 22 para. 1 (elements) | For the purpose of crime ∧ (prepares tools ∨ creates conditions) → preparation for a crime established. | `art22_preparation_iff`, `art22_preparation_negated_iff`, `art22_preparation_edges` |

**Outside this module.** The assessment of “for the purpose of crime”, “preparing tools” and “creating conditions”; the para. 2 leniency (more lenient punishment, mitigation or exemption by reference to the accomplished crime); the boundary with attempt and desistance — all determined by external norms or facts.

**Scope note.** The elements of Article 22 para. 1 are “for the purpose of crime ∧ (prepares tools ∨ creates conditions)”. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CrimePreparationCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CrimePreparationCrime.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第022条.md`; national coverage entries are in [`data/semantic_coverage/criminal-crime-preparation.json`](../../../../data/semantic_coverage/criminal-crime-preparation.json).

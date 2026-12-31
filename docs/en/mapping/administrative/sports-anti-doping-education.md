## Sports Law Art. 58: anti-doping publicity and education

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 58: sports administrative departments of people's governments at or above county level organize and carry out anti-doping publicity and education, and raise anti-doping awareness among sports activity participants and the public.

Module `CnLaw.Semantics.Administrative.Sports.AntiDopingEducation`, namespace `CnLaw.Semantics.Administrative.Sports.AntiDopingEducation`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 58 (publicity and education) | County-level-or-above sports departments organize publicity/education ∧ raise anti-doping awareness of participants and public → Article 58 satisfied. | `art58_anti_doping_education_iff`, `art58_anti_doping_education_negated_iff`, `art58_anti_doping_education_edges` |

**Outside this module.** The assessment of publicity/education work and awareness raising — all determined by external norms or facts.

**Scope note.** Article 58 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingEducation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingEducation.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第058条.md`; national coverage entries are in [`data/semantic_coverage/sports-anti-doping-education.json`](../../../../data/semantic_coverage/sports-anti-doping-education.json).

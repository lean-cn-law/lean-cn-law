## Family Education Promotion Law Art. 13: National Family Education Promotion Week

The Family Education Promotion Law of the PRC (`cn_06_028`, adopted 2021-10-23, effective 2022-01-01), Article 13: the week containing May 15, International Day of Families, each year is the National Family Education Promotion Week.

Module `CnLaw.Semantics.Social.FamilyEducation.FamilyEducationWeek`, namespace `CnLaw.Semantics.Social.FamilyEducation.FamilyEducationWeek`. Distinct from the existing `FamilyEducation` modules; no duplication.

The model precisely checks International Family Day using `Ymd` (year, month, day): `valid = true ∧ month = 5 ∧ day = 15`, and takes the designation of the week containing that day as a fact input.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 13 (promotion week) | International Family Day is a valid Gregorian date and is May 15 ∧ that day's week is the National Family Education Promotion Week → Article 13 satisfied. | `art13_family_education_week_iff`, `art13_family_education_week_negated_iff`, `art13_family_education_week_edges` |

**Outside this module.** The calculation of the exact dates of the week containing that day and activities of the promotion week are determined by external norms or facts.

**Scope note.** Article 13 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Social.FamilyEducation.FamilyEducationWeek`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.FamilyEducationWeek.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_06_028/articles/第013条.md`; national coverage entries are in [`data/semantic_coverage/family-education-week.json`](../../../../data/semantic_coverage/family-education-week.json).

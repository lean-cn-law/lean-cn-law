## Community Corrections Law Art. 55: compulsory education for minors and employment support for subjects aged 16+

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 55: for minor subjects who have not completed compulsory education, the institution shall notify and cooperate with the education department to provide conditions for completion; guardians shall ensure timely enrollment and completion according to law. If a subject aged 16 or above is willing to work, the institution may coordinate relevant departments and units to provide vocational training, employment guidance and assistance.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.MinorEducationEmployment`, namespace `CnLaw.Semantics.CommunityCorrections.MinorEducationEmployment`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 55 para. 1 sentence 1 (institution compulsory education) | Minor not completing compulsory education ∧ notifies/cooperates with education department ∧ provides conditions → sentence satisfied. | `art55_compulsory_education_institution_iff`, `art55_compulsory_education_institution_negated_iff`, `art55_compulsory_education_institution_edges` |
| Article 55 para. 1 sentence 2 (guardian) | Guardian of minor ∧ ensures timely enrollment and completion according to law → sentence satisfied. | `art55_guardian_compulsory_education_iff`, `art55_guardian_compulsory_education_negated_iff`, `art55_guardian_compulsory_education_edges` |
| Article 55 para. 2 (employment support for 16+) | Subject aged 16+ ∧ willing to work ∧ coordinates training and guidance → para. 2 satisfied. | `art55_employment_support_sixteen_plus_iff`, `art55_employment_support_sixteen_plus_negated_iff`, `art55_employment_support_sixteen_plus_edges` |
| Article 55 para. 2 (age threshold, Nat model) | Age ≥ 16 established; age < 16 negated (edges 15/16). | `art55_sixteen_age_threshold_iff`, `art55_sixteen_age_threshold_negated_iff`, `art55_sixteen_age_threshold_edges` |

**Outside this module.** The assessment of “compulsory education”, “education department”, “according to law”, “timely enrollment”, “willingness to work” and “relevant departments and units” — all determined by external norms or facts; “aged 16 or above” is checked by a Nat age-threshold model (edges 15/16).

**Scope note.** Paras. 1 and 2 are conjunctions; a Nat age threshold model covers “aged 16 or above”. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorEducationEmployment`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorEducationEmployment.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第055条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-minor-education-employment.json`](../../../../data/semantic_coverage/community-corrections-minor-education-employment.json).

## Community Corrections Law Art. 39: assistance in education by guardians, family, workplace or school

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 39: guardians, family members, employers or schools of a community correction subject shall assist community correction institutions in the education of the subject.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.EducationAssistance`, namespace `CnLaw.Semantics.CommunityCorrections.EducationAssistance`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 39 (assistance in education) | Guardian/family/workplace/school ∧ assists institution ∧ does education for subject → Article 39 satisfied. | `art39_education_assistance_iff`, `art39_education_assistance_negated_iff`, `art39_education_assistance_edges` |

**Outside this module.** The assessment of “guardian, family member, workplace or school”, “assistance” and “education of the subject” — all determined by external norms or facts.

**Scope note.** Article 39 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EducationAssistance`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EducationAssistance.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第039条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-education-assistance.json`](../../../../data/semantic_coverage/community-corrections-education-assistance.json).

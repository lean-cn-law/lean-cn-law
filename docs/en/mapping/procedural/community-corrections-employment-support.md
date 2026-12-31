## Community Corrections Law Art. 37: vocational training, employment guidance and student support

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 37: community correction institutions may coordinate relevant departments and units to provide vocational skills training and employment guidance according to law for subjects with employment difficulties, and help students among the subjects complete their studies.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentSupport`, namespace `CnLaw.Semantics.CommunityCorrections.EmploymentSupport`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 37 (employment support) | Coordinates departments/units ∧ employment difficulty ∧ vocational training ∧ employment guidance → employment support satisfied. | `art37_employment_support_iff`, `art37_employment_support_negated_iff`, `art37_employment_support_edges` |
| Article 37 (student support) | Student among subjects ∧ helps complete studies → student support satisfied. | `art37_student_support_iff`, `art37_student_support_negated_iff`, `art37_student_support_edges` |

**Outside this module.** The assessment of “relevant departments and units”, “employment difficulty”, “vocational skills training and employment guidance”, “student among the subjects” and “completing studies” — all determined by external norms or facts.

**Scope note.** Employment support of Article 37 is a four-way conjunction; student support is a two-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentSupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentSupport.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第037条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-employment-support.json`](../../../../data/semantic_coverage/community-corrections-employment-support.json).

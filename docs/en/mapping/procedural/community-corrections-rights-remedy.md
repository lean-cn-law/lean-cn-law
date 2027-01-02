## Community Corrections Law Art. 34: protection of lawful rights and complaints

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 34: community correction work shall protect the lawful rights and interests of subjects. Measures and methods shall avoid unnecessary impact on the subject's normal work and life; liberty shall not be restricted or disguisedly restricted except according to law. Subjects who believe their lawful rights are infringed may complain, accuse and report to the people's procuratorate or relevant authorities; accepting authorities shall handle promptly and inform the complainant of the result.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.RightsRemedy`, namespace `CnLaw.Semantics.CommunityCorrections.RightsRemedy`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 34 para. 1 (rights protection) | Protects lawful rights ∧ avoids unnecessary impact ∧ no liberty restriction without law → para. 1 satisfied. | `art34_rights_protection_iff`, `art34_rights_protection_negated_iff`, `art34_rights_protection_edges` |
| Article 34 para. 2 (complaint right) | Believes rights infringed ∧ complains to procuratorate or relevant authority → complaint right satisfied. | `art34_complaint_right_iff`, `art34_complaint_right_negated_iff`, `art34_complaint_right_edges` |
| Article 34 para. 2 (handling and notice) | Handles timely ∧ informs complainant of result → duty satisfied. | `art34_handling_and_notice_iff`, `art34_handling_and_notice_negated_iff`, `art34_handling_and_notice_edges` |

**Outside this module.** The assessment of “lawful rights”, “unnecessary”, “according to law”, “disguised restriction of liberty”, “believes rights infringed” and “prompt handling” — all determined by external norms or facts.

**Scope note.** The three groups of rules in Article 34 are conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.RightsRemedy`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.RightsRemedy.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第034条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-rights-remedy.json`](../../../../data/semantic_coverage/community-corrections-rights-remedy.json).

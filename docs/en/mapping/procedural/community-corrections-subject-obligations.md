## Community Corrections Law Art. 23: obligations of community correction subjects

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 23: during community correction, the subject shall abide by laws and administrative regulations, perform obligations determined by judgments, rulings, temporary execution decisions and other legal documents, observe the supervision and management rules of the State Council justice administration department on reporting, receiving visitors, going out, moving, medical parole, etc., and obey the management of community correction institutions.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.SubjectObligations`, namespace `CnLaw.Semantics.CommunityCorrections.SubjectObligations`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 23 (obligations of subjects) | Abides by laws and administrative regulations ∧ performs legal-document obligations ∧ observes supervision management rules ∧ obeys institution management → Article 23 satisfied. | `art23_subject_obligations_iff`, `art23_subject_obligations_negated_iff`, `art23_subject_obligations_edges` |

**Outside this module.** The assessment of “laws and administrative regulations”, “obligations under legal documents”, “supervision management rules” and “management of community correction institutions” — all determined by external norms or facts.

**Scope note.** Article 23 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.SubjectObligations`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.SubjectObligations.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第023条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-subject-obligations.json`](../../../../data/semantic_coverage/community-corrections-subject-obligations.json).

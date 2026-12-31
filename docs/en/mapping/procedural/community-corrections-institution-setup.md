## Community Corrections Law Art. 9: establishment, approval of institutions and entrustment to judicial offices

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 9: local governments at or above county level establish community correction institutions as needed, responsible for the specific implementation of community correction work. The establishment and revocation of community correction institutions shall be proposed by the justice administration department of the local government at or above county level, and approved according to prescribed authority and procedures. Judicial offices may, upon entrustment by community correction institutions, undertake related community correction work.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.InstitutionSetup`, namespace `CnLaw.Semantics.CommunityCorrections.InstitutionSetup`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 9 para. 1 sentence 1 (setup and implementation) | Local government at/above county level as needed ∧ establishes institution ∧ responsible for implementation → satisfied. | `art9_institution_setup_iff`, `art9_institution_setup_negated_iff`, `art9_institution_setup_edges` |
| Article 9 para. 1 sentence 2 (opinion and approval) | Justice administration department proposes opinion on establishment/revocation ∧ approves under prescribed authority and procedure → satisfied. | `art9_institution_approval_iff`, `art9_institution_approval_negated_iff`, `art9_institution_approval_edges` |
| Article 9 para. 2 (judicial office entrustment) | Judicial office ∧ entrusted by institution ∧ undertakes related work → satisfied. | `art9_judicial_office_entrustment_iff`, `art9_judicial_office_entrustment_negated_iff`, `art9_judicial_office_entrustment_edges` |

**Outside this module.** The assessment of “local governments at or above county level”, “as needed”, “community correction institution”, “prescribed authority and procedures”, “judicial office” and “entrustment” — all determined by external norms or facts.

**Scope note.** The three groups of rules in Article 9 are conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InstitutionSetup`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InstitutionSetup.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第009条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-institution-setup.json`](../../../../data/semantic_coverage/community-corrections-institution-setup.json).

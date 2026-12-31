## Community Corrections Law Art. 12: assistance duties of residents' committees, villagers' committees and related parties

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 12: residents' committees and villagers' committees shall assist community correction institutions in community correction work according to law. Guardians, family members, employers or schools of a community correction subject shall assist community correction institutions in community correction work.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.LocalAssistance`, namespace `CnLaw.Semantics.CommunityCorrections.LocalAssistance`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 12 para. 1 (residents' and villagers' committees) | Residents'/villagers' committee ∧ assists institution according to law ∧ does community correction work → para. 1 satisfied. | `art12_residents_assistance_iff`, `art12_residents_assistance_negated_iff`, `art12_residents_assistance_edges` |
| Article 12 para. 2 (guardians, family, workplace, school) | Guardian/family member/workplace/school ∧ assists institution ∧ does community correction work → para. 2 satisfied. | `art12_related_parties_assistance_iff`, `art12_related_parties_assistance_negated_iff`, `art12_related_parties_assistance_edges` |

**Outside this module.** The assessment of “residents'/villagers' committees”, “assisting according to law”, “guardians, family members, workplace or school”, “assistance” and “community correction work” — all determined by external norms or facts.

**Scope note.** Both paragraphs of Article 12 are three-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LocalAssistance`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LocalAssistance.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第012条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-local-assistance.json`](../../../../data/semantic_coverage/community-corrections-local-assistance.json).

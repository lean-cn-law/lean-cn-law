## Community Corrections Law Art. 60: acts against staff and their close relatives

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 60: if a subject beats, threatens, insults, harasses or retaliates against community correction institution staff, other persons participating according to law, or their close relatives, and the act constitutes a crime, criminal liability shall be pursued according to law; if not constituting a crime, the public security organ shall impose public security administration punishment according to law.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.StaffRetaliation`, namespace `CnLaw.Semantics.CommunityCorrections.StaffRetaliation`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 60 sentence 1 (criminal liability) | Commits act of beating/threatening/insulting/harassing/retaliating ∧ constitutes crime ∧ pursues criminal liability → sentence satisfied. | `art60_criminal_liability_iff`, `art60_criminal_liability_negated_iff`, `art60_criminal_liability_edges` |
| Article 60 sentence 2 (public security penalty) | Commits act ∧ does not constitute crime ∧ public security organ penalizes according to law → sentence satisfied. | `art60_public_security_penalty_iff`, `art60_public_security_penalty_negated_iff`, `art60_public_security_penalty_edges` |

**Outside this module.** The assessment of the listed acts, “staff and other participants and their close relatives”, “constitutes a crime”, “does not constitute a crime” and “public security punishment” — all determined by external norms or facts.

**Scope note.** Both sentences of Article 60 are three-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StaffRetaliation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StaffRetaliation.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第060条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-staff-retaliation.json`](../../../../data/semantic_coverage/community-corrections-staff-retaliation.json).

## Community Corrections Law Art. 60: acts against staff and their close relatives

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 60: if a subject beats, threatens, insults, harasses or retaliates against community correction institution staff, other persons participating according to law, or their close relatives, and the act constitutes a crime, criminal liability shall be pursued according to law; if not constituting a crime, the public security organ shall impose public security administration punishment according to law.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.StaffRetaliation` · namespace `CnLaw.Semantics.CommunityCorrections.StaffRetaliation`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Criminal liability | All common prerequisites hold and the act constitutes a crime. | `art60_criminal_liability_iff`, `art60_criminal_liability_negated_iff`, `art60_criminal_liability_edges` |
| Public security penalty | The same prerequisites hold and criminality is ruled out. | `art60_public_security_penalty_iff`, `art60_public_security_penalty_negated_iff`, `art60_public_security_penalty_edges` |
| Exclusivity | A single finding cannot select both routes. | `art60_paths_exclusive` |
| Implementation | For each applicable route check actual enforcement, criminal first. | `art60_implementation_iff`, `art60_implementation_negated_iff`, `art60_implementation_edges` |

Both routes concern the same act at the same time. The actor must be a person subject to community correction. At least one listed act must have occurred, namely beating, threatening, insulting, harassing or retaliating. The target must be a staff member, another lawful participant in community correction, or a close relative of either.

When these prerequisites hold, a crime requires criminal proceedings. A finding that the act does not constitute a crime calls for a public security penalty imposed by the public security organ. If criminality remains undetermined, both routes remain open. A negated common prerequisite rules out both routes. Each route is also ruled out by the opposite finding on criminality.

A separate pair of results checks whether the required measures were actually taken. Each result requires both the relevant route and evidence of its implementation. A negative result on its own does not establish a failure to act. Identities, conduct, criminality and enforcement are external findings.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第060条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-staff-retaliation.json`](../../../../data/semantic_coverage/community-corrections-staff-retaliation.json).

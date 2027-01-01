## Community Corrections Law Art. 61: misconduct of staff and other State functionaries, disciplinary action and criminal liability

[Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 61. The six items cover using a position or work opportunity to solicit or accept bribes, neglecting statutory duties, corporal punishment, abuse or unlawful direct or disguised restrictions of personal liberty, disclosure of protected information, retaliation against persons under community correction for lawful petitions, accusations or reports, and other disciplinary violations or unlawful acts.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.OfficialLiability` · namespace `CnLaw.Semantics.CommunityCorrections.OfficialLiability`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Art. 61 items 1–6 | Any established act suffices. All six negatives exclude coverage. | `art61_listed_acts_iff`, `art61_listed_acts_negated_iff`, `art61_listed_acts_edges` |
| Discipline | Both identity and conduct must be established. | `art61_disciplinary_liability_iff`, `art61_disciplinary_liability_negated_iff`, `art61_disciplinary_liability_edges` |
| Criminal liability | The same identity and conduct findings plus criminality. | `art61_criminal_liability_iff`, `art61_criminal_liability_negated_iff`, `art61_criminal_liability_edges` |
| Shared findings | A negative or unresolved conduct finding prevents a positive conclusion on either route. Criminal liability here entails the grounds for discipline. | `art61_no_listed_act`, `art61_listed_act_undetermined`, `art61_criminal_implies_discipline` |
| Performance | For each measure, check both applicability and actual enforcement. | `art61_performance_iff`, `art61_performance_negated_iff`, `art61_performance_edges` |

One record holds all six findings for the same person and incident. One established act suffices. Only six negative findings rule out the conduct requirement. With no positive finding and at least one unresolved item, the requirement remains undetermined. Identity, conduct and criminality are external findings.

Staff of a community correction institution and other state functionaries are subject to disciplinary action for any listed act. If that act constitutes a crime, criminal liability must also be pursued according to law. Both results use the same conduct record and are independent of actual enforcement. The two performance results check applicability and implementation, first for discipline and then for criminal liability. A negative result can reflect either inapplicability or lack of enforcement.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第061条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-official-liability.json`](../../../../data/semantic_coverage/community-corrections-official-liability.json).

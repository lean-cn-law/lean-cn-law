## Community Corrections Law Art. 61: misconduct of staff and other State functionaries, disciplinary action and criminal liability

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 61: staff and other State functionaries who commit any of the listed acts shall be given disciplinary action; if constituting a crime, criminal liability shall be pursued according to law. Listed acts: (1) soliciting or accepting bribes using position; (2) failing to perform statutory duties; (3) corporal punishment, abuse, or unlawful restriction of liberty; (4) leaking secrets; (5) retaliating against complainants; (6) other disciplinary or illegal acts.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.OfficialLiability`, namespace `CnLaw.Semantics.CommunityCorrections.OfficialLiability`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 61 (disciplinary action) | Staff/other State functionary ∧ commits one of listed acts ∧ disciplinary action imposed → requirement satisfied. | `art61_disciplinary_liability_iff`, `art61_disciplinary_liability_negated_iff`, `art61_disciplinary_liability_edges` |
| Article 61 (criminal liability) | Staff/other State functionary ∧ commits one of listed acts ∧ constitutes crime ∧ criminal liability pursued → requirement satisfied. | `art61_criminal_liability_iff`, `art61_criminal_liability_negated_iff`, `art61_criminal_liability_edges` |
| Article 61 (listed acts (1)–(6)) | Any of acts (1)–(6) established → “one of the following acts” established. | `art61_listed_acts_iff`, `art61_listed_acts_negated_iff`, `art61_listed_acts_edges` |

**Outside this module.** The assessment of specific listed acts — all determined by external norms or facts.

**Scope note.** Disciplinary action and criminal liability of Article 61 are conjunctions; listed acts (1)–(6) are a disjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.OfficialLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.OfficialLiability.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第061条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-official-liability.json`](../../../../data/semantic_coverage/community-corrections-official-liability.json).

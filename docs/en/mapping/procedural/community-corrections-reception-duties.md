## Community Corrections Law Art. 22: reception, verification and announcement duties

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 22: community correction institutions shall lawfully receive community correction subjects, check legal documents, verify identity, handle reception registration, establish archives, and announce the subject's criminal facts, the term of community correction and the rules to be observed.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.ReceptionDuties`, namespace `CnLaw.Semantics.CommunityCorrections.ReceptionDuties`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 22 (reception, verification and filing) | Receives according to law ∧ checks legal documents ∧ verifies identity ∧ handles registration ∧ establishes archive ∧ announces criminal facts, term and rules → reception duty satisfied. | `art22_reception_duties_iff`, `art22_reception_duties_negated_iff`, `art22_reception_duties_edges` |
| Article 22 (announcement content) | Announces criminal facts ∧ announces term ∧ announces rules → announcement requirement satisfied. | `art22_announcement_content_iff`, `art22_announcement_content_negated_iff`, `art22_announcement_content_edges` |

**Outside this module.** The assessment of “lawful reception”, “legal documents”, “identity”, “reception registration”, “archives”, “criminal facts”, “term of community correction” and “rules to be observed” — all determined by external norms or facts.

**Scope note.** The reception and filing duty of Article 22 is a six-way conjunction; the announcement content is a three-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ReceptionDuties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ReceptionDuties.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第022条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-reception-duties.json`](../../../../data/semantic_coverage/community-corrections-reception-duties.json).

## Community Corrections Law Art. 30: search upon loss of contact, cooperation and follow-up handling

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 30: if a subject loses contact, the community correction institution shall immediately organize a search, and public security organs and other relevant units and persons shall cooperate and assist. After finding the subject, it shall handle the matter according to law in light of the circumstances.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.LostContact`, namespace `CnLaw.Semantics.CommunityCorrections.LostContact`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 30 sentence 1 (organizing search) | Subject loses contact ∧ immediately organizes search → search requirement satisfied. | `art30_search_iff`, `art30_search_negated_iff`, `art30_search_edges` |
| Article 30 sentence 1 (cooperation) | Subject loses contact ∧ relevant units and persons cooperate → cooperation requirement satisfied. | `art30_cooperation_iff`, `art30_cooperation_negated_iff`, `art30_cooperation_edges` |
| Article 30 sentence 2 (handling after finding) | Finds subject ∧ handles according to circumstances and law → sentence satisfied. | `art30_handling_after_finding_iff`, `art30_handling_after_finding_negated_iff`, `art30_handling_after_finding_edges` |

**Outside this module.** The assessment of “loss of contact”, “immediately organizes search”, “relevant units and persons” and “handling according to circumstances and law” — all determined by external norms or facts.

**Scope note.** The three groups of rules in Article 30 are two-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LostContact`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LostContact.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第030条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-lost-contact.json`](../../../../data/semantic_coverage/community-corrections-lost-contact.json).

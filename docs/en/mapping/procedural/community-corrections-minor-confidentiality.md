## Community Corrections Law Art. 54: confidentiality of minors' identity and archive information

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 54: staff and other participants shall keep confidential the identity information of minors obtained in the course of duties. Except for judicial case needs or query by relevant units under State regulations, archive information of minor subjects shall not be provided to any unit or individual. Lawfully querying units shall keep the information confidential.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.MinorConfidentiality`, namespace `CnLaw.Semantics.CommunityCorrections.MinorConfidentiality`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 54 para. 1 (identity confidentiality) | Staff/participant ∧ obtains minor identity info ∧ keeps confidential → para. 1 satisfied. | `art54_identity_confidentiality_iff`, `art54_identity_confidentiality_negated_iff`, `art54_identity_confidentiality_edges` |
| Article 54 para. 2 sentence 1 (archives exception) | Minor archive info ∧ judicial case need or authorized query → exception satisfied. | `art54_archive_exception_iff`, `art54_archive_exception_negated_iff`, `art54_archive_exception_edges` |
| Article 54 para. 2 sentence 1 (prohibition) | Minor archive info ∧ no exception → prohibition satisfied. | `art54_archive_prohibition_iff`, `art54_archive_prohibition_negated_iff`, `art54_archive_prohibition_edges` |
| Article 54 para. 2 sentence 2 (querying unit) | Lawfully querying unit ∧ keeps information confidential → sentence satisfied. | `art54_querying_unit_confidentiality_iff`, `art54_querying_unit_confidentiality_negated_iff`, `art54_querying_unit_confidentiality_edges` |

**Outside this module.** The assessment of “minor identity information”, “obtained in the course of duties”, “judicial case need”, “query under State regulations”, “archive information” and “lawfully querying unit” — all determined by external norms or facts.

**Scope note.** The four groups of rules in Article 54 are conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorConfidentiality`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorConfidentiality.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第054条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-minor-confidentiality.json`](../../../../data/semantic_coverage/community-corrections-minor-confidentiality.json).

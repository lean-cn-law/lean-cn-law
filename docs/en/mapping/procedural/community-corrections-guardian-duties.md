## Community Corrections Law Art. 53: guardianship responsibility for minor subjects

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 53: guardians of minor subjects shall fulfill guardianship responsibility and undertake support, discipline and other obligations. If a guardian neglects guardianship duties, the institution shall urge and educate them to perform; if the guardian refuses, the institution shall notify relevant departments to handle according to law.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.GuardianDuties`, namespace `CnLaw.Semantics.CommunityCorrections.GuardianDuties`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 53 para. 1 (guardianship responsibility) | Guardian of minor subject ∧ fulfills guardianship ∧ undertakes support/discipline → para. 1 satisfied. | `art53_guardian_duties_iff`, `art53_guardian_duties_negated_iff`, `art53_guardian_duties_edges` |
| Article 53 para. 2 sentence 1 (neglect) | Guardian neglects ∧ institution urges and educates → sentence satisfied. | `art53_guardian_neglect_remedy_iff`, `art53_guardian_neglect_remedy_negated_iff`, `art53_guardian_neglect_remedy_edges` |
| Article 53 para. 2 sentence 2 (refusal) | Guardian refuses ∧ notifies departments for handling → sentence satisfied. | `art53_guardian_refusal_handling_iff`, `art53_guardian_refusal_handling_negated_iff`, `art53_guardian_refusal_handling_edges` |

**Outside this module.** The assessment of “guardianship responsibility”, “support and discipline obligations”, “neglect”, “urge and educate”, “refusal” and “relevant departments handling according to law” — all determined by external norms or facts.

**Scope note.** The three groups of rules in Article 53 are conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.GuardianDuties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.GuardianDuties.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第053条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-guardian-duties.json`](../../../../data/semantic_coverage/community-corrections-guardian-duties.json).

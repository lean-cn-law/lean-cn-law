## Community Corrections Law Art. 33: commutation proposals, court deadline, service and copies

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 33: if a subject meets the commutation conditions in the Criminal Law, the institution shall propose commutation to the intermediate or higher people's court at the place of execution and copy the proposal to the procuratorate at the same level. The court shall rule within 30 days after receiving the proposal, serve the ruling on the institution, and copy it to the procuratorate and public security organ.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.CommutationProcedure`, namespace `CnLaw.Semantics.CommunityCorrections.CommutationProcedure`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 33 para. 1 (commutation proposal) | Meets Criminal Law conditions ∧ proposes to intermediate or higher court at execution place ∧ copies to same-level procuratorate → para. 1 satisfied. | `art33_commutation_proposal_iff`, `art33_commutation_proposal_negated_iff`, `art33_commutation_proposal_edges` |
| Article 33 para. 2 (30-day deadline) | Days since receipt ≤ 30 → deadline satisfied (Article 99 includes the boundary). | `art33_rule_deadline_iff`, `art33_rule_deadline_negated_iff`, `art33_rule_deadline_edges` |
| Article 33 para. 2 (service and copy) | Makes ruling ∧ serves institution ∧ copies procuratorate and public security → para. 2 satisfied. | `art33_ruling_service_iff`, `art33_ruling_service_negated_iff`, `art33_ruling_service_edges` |

**Outside this module.** The assessment of “commutation conditions in the Criminal Law”, “intermediate or higher court at the execution place”, “same-level procuratorate” and “after receipt” — all determined by external norms or facts.

**Scope note.** Para. 1 is a three-way conjunction; para. 2 includes a Nat deadline model (30 days, Article 99 includes the boundary; edges 29/30/31) and a three-way service/copy conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CommutationProcedure`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CommutationProcedure.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第033条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-commutation-procedure.json`](../../../../data/semantic_coverage/community-corrections-commutation-procedure.json).

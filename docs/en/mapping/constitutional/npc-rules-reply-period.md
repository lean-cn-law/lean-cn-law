---

## Rules of Procedure of the National People's Congress · Article 32 reply deadlines and re-handling

[Rules of Procedure of the National People's Congress](https://flk.npc.gov.cn/) (effective 2021-03-12, current text `cn_02_014`, checked 2026-12-15).
Module `CnLaw.Semantics.Constitutional.Organization.RulesReplyDeadline`, namespace `CnLaw.Semantics.RulesReplyDeadline`. Tracks [legal review claim #442](https://github.com/lean-cn-law/lean-cn-law/issues/442).

| Provision | Rule and scope of proof | Public theorems |
|---|---|---|
| Art. 32, first sentence | The three-month ordinary period and six-month outer limit for the first reply, compared in whole months without conversion to fixed days. The three-valued output distinguishes a completed timely reply (established), a deadline lapsed without reply (negated), and no reply yet while still in period (undetermined); `elapsedMonths` rounds down, so "three months and one day" counts as three months and strict lateness is left to external verification against actual dates. | `firstReply_normal_iff`, `firstReply_outerCap_iff`, `firstReply_boundaries` |
| Art. 32, second sentence | After a representative is dissatisfied and raises an opinion, and the office hands the matter over, the relevant organ or organization, or its superior, must re-study, handle and reply. | `secondReplyDuty_iff` |
| Art. 32, second sentence | Missing re-reply deadline: analogy to six months, analogy to three months, and no fixed period are recorded as candidates, all `unverified`; each candidate applies only where the re-handling duty is established and compares the second referral's own elapsed months (`secondElapsedMonths`, `secondReplied`) rather than reusing the first reply's elapsed months. | `secondReply_candidates_unverified_and_disagree`, `secondReply_analogy_periods_diverge` |

**Synthetic comparison** At 3 whole months the first-reply ordinary period holds; 4 months exceeds the ordinary period; 6 months remains within the outer limit; 7 months exceeds it. With no reply yet but still in period (e.g. month 1), both the ordinary period and the outer limit remain undetermined; with no reply at month 4 the ordinary period is negated while the outer limit remains undetermined; with no reply at month 7 the outer limit is negated. For a second reply already made at month 7, the six-month analogy and no-deadline candidates diverge; at month 4 the three-month and six-month analogies diverge.

**Pending review** The second sentence of Article 32 only says “并负责答复” and specifies neither the starting point nor a reply period. Whether the first-reply three-month or six-month period applies by analogy, or another rule supplements it, requires legal review. Every candidate is `unverified` and outside the current rule set; no characterization as legislative defect, interpretive gap or deliberate leave is asserted. Defect-prevention only; not entered as a defect; pending legal review.

## Which outcomes change for an investor with exactly half of the capital?

Module and namespace `CnLaw.Findings.CompanyHalfControl`. The [review](https://github.com/lean-cn-law/lean-cn-law/issues/3884) and [earlier discussion](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-7642728683) challenge the claim that an equal investor can carry any resolution. The [proofs](../../../../CnLaw/Findings/CompanyHalfControl.lean) keep capital, votes, significant influence and actual control separate.

### A single vote matters

Consider a limited liability company under the [Company Law](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html) as revised in 2023, effective 1 July 2024. A and B contribute RMB 5 million each. Assume a compliant procedure and the statutory minimum for an ordinary resolution. Count all 100 votes.

- With proportional voting, A alone can block passage but falls one vote short of carrying the motion.
- A valid charter giving A 60 votes changes the voting result. The validity of that charter, significant influence over resolutions and the ability to direct corporate conduct all need independent evidence.

[Both readings of Article 265, item 2](../../../../CnLaw/Semantics/CivilCommercial/Company/LegalLiabilityAndSupplementary.lean) require more than half in the first limb. The strict reading applies the influence test below half. The systematic reading also applies it at exactly half. Both are pending legal review.

### One investor, two consequences

A owns exactly half. Assume abuse of shareholder rights causing serious harm and a request by the other shareholder B for a buyout at a reasonable price under Article 89(3). Separately, assume A instructed a director to act to the detriment of the company. Each cell shows the strict result followed by the systematic one.

| Significant influence | Actual control | B's buyout claim | Joint and several liability with the director |
| --- | --- | --- | --- |
| Yes | Yes | No → Yes | Yes → Yes |
| Yes | No | No → Yes | No → Yes |
| Yes | Open | No → Yes | Open → Yes |
| Open | No | No → Open | No → Open |
| No | No | No → No | No → No |

“No” concerns only the indicated route. If instructions are disproved, Article 192 fails under both readings. The dissent route under Article 89(1) remains separate. This comparison leaves related-party status under Article 265, item 4 open.

### Sources and proofs

| Existing model | Question resolved | Proofs |
| --- | --- | --- |
| [Articles 65 and 66(2)](../../../../CnLaw/Semantics/CivilCommercial/Company/LlcGovernance.lean) | An ordinary resolution needs more than half of all voting rights. Compare an even split with a charter allocating 60 votes | `ordinary_iff`, `tied_votes`, `charter_vote_comparison` |
| [Article 265, items 2 and 3](../../../../CnLaw/Semantics/CivilCommercial/Company/LegalLiabilityAndSupplementary.lean) | At exactly half of a positive total the strict result is negative and the alternative preserves the evidence state of influence. Elsewhere all three states agree. Neither candidate is active | `at_half_status`, `away_from_half`, `both_pending_review` |
| [Article 89(1) and (3)](../../../../CnLaw/Semantics/CivilCommercial/Company/LlcEquityTransfer.lean) | A newly established claim needs exactly half, influence, a different shareholder as claimant, abuse and resulting serious harm. At half a shift to an open result also counts as a change. Dissent stays separate | `buyout_iff`, `buyout_gain_iff`, `buyout_difference_iff`, `dissent_unchanged` |
| [Article 192](../../../../CnLaw/Semantics/CivilCommercial/Company/DirectorsOfficersDuties.lean) | At half, with influence, instructions and harm established, liability becomes established only if actual control was unconfirmed. Once actual control is established, instructions and harm determine the result | `joint_iff`, `joint_gain_iff`, `joint_difference_iff`, `actual_controller` |
| Examples above | Both roles proven, influence open, actual control open and instructions disproved | `buyout_only_changes`, `pending_influence`, `pending_actual_controller` |

The [proof links](../../../../data/defect_findings/company_half_control.json) use national semantic record `b6eddccdca4c` under primary entry `44da87991ded`. Regeneration updates this example and its proof links while preserving the classification, archived reports and prior proofs.

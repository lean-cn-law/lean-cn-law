## An ad hoc award lacks a seal and one signature. Which fact changes the result?

Module and namespace `CnLaw.Findings.NationalAudit.TribunalAwardForm`. A [review of item 3](https://github.com/lean-cn-law/lean-cn-law/issues/449#issuecomment-8034442221) asks which general rules can apply to a tribunal with no administering institution. The [proofs](../../../../CnLaw/Findings/NationalAudit/TribunalAwardForm.lean) compare two readings of Article 78.

### Vary only the reason for the missing signature

Two enterprises registered in a pilot free trade zone have a foreign-related, non-maritime dispute. They agree in writing to arbitration seated in China. Assume the three arbitrators are qualified, follow the agreed rules and reach a decision under Article 66. No institution administers the case. The award contains all required information. Two arbitrators sign and the third does not.

| Third arbitrator | Apply the seal clause to both types of arbitration | Require a seal only in institutional cases | Reason |
| --- | --- | --- | --- |
| Dissents | Fail | Pass | Article 67 permits a dissenter to omit a signature. Only the seal issue remains. |
| Does not dissent | Fail | Fail | A required signature is missing. |
| Position unknown | Fail | Undetermined | The signature exception still needs evidence. |

In an institutional case both readings check whether the administering institution actually stamped the award. Evidence identifying the institution alone leaves that question open.

### Reproduce the checks

The [Arbitration Law](https://legalinfo.moj.gov.cn/pub/sfbzhfx/zt/2025nzt0120/xcgvxxddzcf/202509/t20250915_525094.html) was revised on 12 September 2025 and took effect on 1 March 2026. The [article corpus](../../../../corpus/national/cn_09_004/source.json) uses the revision date.

1. Check the [Article 82 route](../../../../CnLaw/Semantics/Procedural/Arbitration/ForeignReview.lean#L162-L201). Foreign-related maritime disputes have a separate route. If eligibility remains open, the form results are conditional.
2. Under Articles 66 and 67, establish the decision and full roster, then check signatures and dissent member by member. Confirm claims, outcome, allocation of costs and date. The parties may agree to omit the disputed facts and reasons. Otherwise check both.
3. Apply Articles 78 and 89. The [initial test](../../../../CnLaw/Findings/NationalAudit/CriminalProcedural.lean#L290-L316) asks whether an institutional seal is available. Its proposed alternative always returns true. The new test checks the shared requirements separately. A borrowed seal cannot establish that the administering institution stamped the award.
4. Read [filing](../../../../CnLaw/Semantics/Procedural/Arbitration/ForeignReview.lean#L239-L321) separately. Assume formation on 5 March 2026, working days on 6, 9, 10 and 11 March and rest days on 7 and 8 March. Filing the parties' names, seat, tribunal composition and rules with the arbitration association is timely on 10 March, the third working day, and late on 11 March. Changing the filing day leaves both form results intact.

The scope of Article 78 remains open for legal review. Validity, setting aside, refusal of enforcement and consequences of a filing defect require separate analysis. The comparison excludes Hainan's local rules and additional form requirements agreed by the parties.

### Proof index

| Check | Proofs |
| --- | --- |
| Signatures, dissent and missing evidence | `signature_iff`, `signature_missing_iff`, `dissent_unknown` |
| Shared requirements for any nonempty roster and the omission exception | `common_iff`, `common_rejected_iff`, `text_exception` |
| Institutional agreement and availability versus actual stamping | `institution_checks_stamp`, `institution_equivalent`, `availability_insufficient` |
| Opposite results, shared failure, uncertain dissent and a missing signature | `special_results`, `opposite_iff`, `same_result_iff`, `no_substitute`, `unsigned_third` |
| An eligible disagreement, route checks and independent filing dates | `eligible_split_iff`, `eligible_disagreement`, `scope_checks`, `notice_independent`, `notice_boundary` |

The [proof links](../../../../data/defect_findings/arbitration_award_form.json) use the existing candidate `c1e21a2cc0e3`.

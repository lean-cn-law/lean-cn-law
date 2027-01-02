# What can the parties challenge if they receive only a computation result?

[中文](../../../mapping/cross-department/minimal-evidence-verification.md) · [Lean proofs](../../../../CnLaw/Findings/MinimalEvidenceVerification.lean)

Namespace `CnLaw.Findings.MinimalEvidenceVerification`

An interpretation for legal review. A platform holds records of a disputed automated decision mixed with other people's data. A court can separate **what to preserve, who checks it and what the parties see**. Each of the three approaches below can allow meaningful review under specified conditions. Each can also fail. Define the issue first, then identify what the court, reviewers and parties each need.

## Two scores of 62

Suppose a score of 60 passes and a disputed item adds five points. A starts at 57 and receives the points. B starts at 62 without them. Even if the electronic records of both scores are notarized as to content and no counter-evidence suffices to overturn that finding, the scores show only that both passed. Removing the disputed item reverses only A's decision.

| Question | Computed information for the parties, assuming all other safeguards | What still needs checking | Lean proof |
| --- | --- | --- | --- |
| Did this person pass? | Pass or fail | Link to the person, decision and historical version | `scope_tests` |
| Did the item change the decision? | Outcome and whether removal reverses it | Other inputs and rules held fixed, ability to contest omissions or substitutions | `changed_iff` |
| Did the person beat a competing applicant? | Both answers above may be insufficient | If the outcome depends on the other person's status, revisit the question, audience and necessary scope | `ranking_needs_review` |

`Determines` requires any two histories with the same visible information to give the same answer. Reversing the relation tests whether a disclosure stays within a justified limit. `report_iff` and `scope_tests` check both directions for all histories. `exact_scope` applies only to the four report formats and the strict limit in this example. Explanations of rules, errors and procedures for objections remain separate requirements.

`changed_iff` proves that removal reverses the decision if and only if the item is present and the base score is 55 through 59. `authentic_score_still_insufficient` adds the same authenticity confirmation to both scores. The item’s effect remains indeterminate from those observations. These scores are hypothetical.

**A result can reveal another person's status without access to raw records.** Suppose a passing candidate wins only if someone else has not taken the place. A candidate who knows they passed can infer that someone else took the place from the loss alone (`outcome_reveals_peer`). Restricting review to an intermediary cannot prevent this inference. Revisit the question, audience and safeguards. In `combined_queries`, a count of two people's flags and one's own flag each fail to determine the other's status across all histories, but together they reveal it. Only the specified deterministic outputs are tested. Background knowledge and query sequences are not exhaustively modelled.

## What may a court require?

1. **Identify the procedure.** [Civil Procedure Law](https://ipc.court.gov.cn/zh-cn/news/view-6231.html) arts. 67 and 70 cover investigation and assistance. Arts. 79 and 83 address appraisal and inspection. The [SPC interpretation](https://ipc.court.gov.cn/zh-cn/news/view-6228.html), arts. 94–96, distinguishes applications from investigation on the court's own initiative. In pending litigation, Civil Procedure Law art. 84 separately requires a risk of loss or later difficulty obtaining the evidence. Querying existing records, rerunning a historical model and building an execution environment impose different burdens. Authority, necessity and feasibility for the latter two require separate examination. The model infers no general duty to develop tools.
2. **Preserve a reviewable record.** [SPC civil evidence provisions](https://www.court.gov.cn/zixun/xiangqing/212721.html), art. 23, applies when a court collects or preserves electronic data. Request the original medium. If providing it presents real difficulty, a copy may be supplied and the court must record its origin and production in the investigation record. Art. 27(2) requires a separate preservation record even when the original medium is provided. Document how to verify historical inputs, version, query bounds and results. A current run may differ. Art. 15 separately governs originals submitted by parties. Authenticity under arts. 93–94 leaves relevance and weight open.
3. **Make objections testable.** Civil Procedure Law art. 71 and the SPC interpretation, arts. 103–104, address presentation, examination and confidentiality. Here the material is disputed and must be presented. Parties should be able to question the source, method, relevance and weight, identify an erroneous input and receive a response. Both sides must participate even in private. Under art. 34 of the civil evidence provisions, materials not examined by the parties cannot serve as the basis of an appraisal. Supervised review cannot replace that examination. Prior acknowledgment explained at trial falls outside the example.
4. **Check collection and later use separately.** [Personal Information Protection Law](https://www.cac.gov.cn/2021-08/20/c_1631050028355286.htm) art. 6(1) addresses purpose, direct relation and the impact on individual rights. Art. 6(2) limits collection. Art. 34 limits state organs to their powers, procedures and necessary scope. The platform needs a basis under art. 13 and appropriate retention and security under arts. 19 and 51. Local processing can read too much. Repeated queries or linkage with external data can identify others. Third-party personal information and personal privacy under Civil Procedure Law art. 71 require separate analysis.

The example limits the parties’ computed answers to the issue at hand. An extra bit about the person’s own counterfactual may exceed this assumed limit without harming another person. Consider separately the right to an explanation and related rights under art. 24(3) of the Personal Information Protection Law for automated decisions with significant effects, and the right to consult and copy one's own information and its exceptions under art. 45.

For network data, [art. 9 of the Network Data Security Management Regulations](https://xzfg.moj.gov.cn/front/law/detail?LawID=1734) requires safeguards. For covered recommendation services, see also [the algorithmic recommendation provisions, arts. 2 and 16](https://www.cac.gov.cn/2022-01/04/c_1642894606364259.htm) on scope and public information. General disclosure leaves open which data and rules were used in one decision. Neither provision specifies a technology for this evidentiary task.

## Testing each approach

Assume a complete preservation record, real difficulty providing the original medium, a documented copy including its source and production, and examination by both parties in private. Each cell varies one condition. The two technical checks for each method require external evidence and are combined by conjunction. The examples test one route at a time, although arrangements can be combined.

| Approach | Authenticity review and historical link | Effective challenge | Protection of others | Lean proof |
| --- | --- | --- | --- | --- |
| Local query | Keep the snapshot and query log. A current screenshot may omit the filters used | Allow objections to the filters. Court-only access with no opportunity to object fails | Bound the population, dates and fields. Reading unrelated records fails | `local_query_tests` |
| Trusted execution environment | Verify configuration and input-output links. Using a later model still fails | Explain run conditions. No direct or supervised check fails | Limit exports and repeated queries. Revealing an irrelevant third-party flag fails | `trusted_environment_tests` |
| Verifiable result alone | Check the exact proposition. Verifying a different rule fails | Explain input scope and comparison. No explanation or review channel fails | Check combined outputs. Residual identification of unrelated people fails | `result_tests` |

- `Source` distinguishes court preservation, court investigation and the form of a party submission. Examine the acquisition route separately for each item. The court retains its role under arts. 93–94.
- `result_without_record` distinguishes limited delivery to parties from a lack of reviewable material even for the court. In the positive case the parties learn the method and can obtain responses to objections. Direct inspection of underlying material requires reclassification by actual access. `appraisal_requires_examination` separates examination of the appraisal materials from challenging the report. Supervised review is a research assumption. The sources establish no general substitute for examination by the parties.
- `reviewed_iff` separately checks the historical link, challenge, safeguards for others, the additional disclosure limit and what actually occurred in court. The art. 71 model covers presentation, mutual examination and restrictions on public presentation of protected material. Confidentiality outside court requires separate scrutiny. Arts. 105 and 106 of the SPC interpretation respectively address overall assessment with public reasons and results, and the exclusion of evidence obtained or formed by specified unlawful means. Failure of a model condition alone does not decide exclusion, obstruction, infringement or causation of loss.

## Comparing the two minima

[Art. 27(3) of the evidence provisions](https://www.court.gov.cn/zixun/xiangqing/212721.html) requires the least impact on the holder's interests consistent with preservation. The holder may face downtime or exposure of business secrets. Other people face access, identification and reuse. Suppose lower ranks mean less impact. A local query ranks (1, 2) and a restricted environment (2, 1). If these alone qualify, `split_minima` proves there is no joint minimum. Narrowing the local query could justify a fresh comparison. This result establishes neither priority nor a statutory conflict.

1. `Proposal` contains only prospective plans, authority and feasibility assessments. Check the authority for existing records, reruns and building an environment separately. `Execution` receives actual facts afterwards. `stages_independent` shows how an initially feasible local query can still fail review if no log was kept.
2. `ComparisonKey` requires the same evidence (including time and version), purpose and audience (including permissions). The question fixes a common disclosure limit. Validate the identifiers against the case file. `unrelated_ignored` proves that adding an unrelated option cannot change the result. Justify completeness, impact ranks and identifiers separately. An empty list does not prove global optimality.
3. `relation` distinguishes dominance in either direction, ties, trade-offs, pending assessment and different domains. `tradeoff_iff` characterizes a trade-off when both ranks are known. `jointMinimum` asks only whether this option reaches both minima on the list. A single known disadvantage can disprove this while leaving dominance unresolved.
4. The three results are established, negated and undetermined. A lighter option known to miss the issue is irrelevant. Unknown qualification or impact may leave the comparison pending. See `jointMinimum_iff`, `jointMinimum_negated_iff` and `jointMinimum_pending_iff` for the respective conditions. Pending comparisons do not compel delay. Urgency, downtime and security under art. 26 of the civil evidence provisions require separate review.

## How far do the cases go?

- [SPC (2020) Zhi Min Zhong 1164](https://ipc.court.gov.cn/zh-cn/news/view-1408.html) records pre-action evidence preservation through inspection in 2016. The lower court ran commands on six servers and five computers sampled at an agreed rate and recorded screenshots. It illustrates bounded inspection without validating every sample. This predates the civil evidence provisions as amended in 2019 and the Personal Information Protection Law. The model addresses pending litigation.
- [SPC (2022) Zhi Min Zhong 1592](https://ipc.court.gov.cn/zh-cn/news/view-4657.html) records refusal of an on-site check requested by the court of whether software could produce data and curves corresponding to eight products. The request tested a specific defence. It imposes no general duty to build tools.
- [Hangzhou Internet Court, second case in its 25 January 2019 account](https://m.thepaper.cn/newsDetail_forward_2912071). The claimant used a trusted execution interface to capture a web page, source code and logs. The court also examined qualifications, origin, generation, transmission and integrity. The court posted the account on The Paper’s government channel without a docket number. Preservation by the claimant of an external page predated both instruments and does not establish authority to order new equipment for internal algorithms.
- [SPC (2021) Zhi Min Zhong 2365](https://ipc.court.gov.cn/zh-cn/news/view-3837.html) accepted the authenticity of a notarization process and a website's back-end page while reserving relevance and weight for assessment with the whole record. It did not rule on the sufficiency of a standalone computation proof.
- [Guangdong courts, personal information case 4, Tian v property manager](https://www.gdcourts.gov.cn/gsxx/quanweifabu/anlihuicui/content/mpost_1388509.html) examined identifiability after masking fields. The case concerned posting a judgment. Its relevance here is limited to residual identification.

## Further proofs

| Claim tested | Lean theorems |
| --- | --- |
| A cap that does not answer the issue rules out every report within it. Exactly one of four scopes is adequate and within the cap. | `disclosure_possible_iff`, `report_iff`, `exact_scope` |
| A final score, even with a finding of authenticity, does not establish the effect of the disputed item. | `score_insufficient`, `authentic_score_still_insufficient` |
| Combining two answers or using prior knowledge of passing can reveal another person's status. | `combined_queries`, `outcome_reveals_peer` |
| Under the stated assumptions, review requires presentation, examination, confidentiality and the correct scope. | `reviewed_iff`, `reviewed_scope`, `sample_status` |
| Check how evidence was obtained, copied and recorded. Examine privacy and public presentation separately. | `procedure_tests`, `copy_status`, `personal_privacy_tests` |
| Exceeding the assumed cap on one's own data and revealing peer information can occur separately. Results alone still need a reviewable record. | `separate_limits`, `result_without_record` |
| The appraisal route requires examination of the materials and an opportunity to contest the opinion. | `appraisal_requires_examination`, `appraisal_status` |
| Consider preservation authority, planned safeguards and actual performance separately. | `preservation_tests`, `stages_independent` |
| Exclude alternatives with a different preservation target, purpose or audience. | `unrelated_ignored`, `comparison_domain_tests` |
| Characterize each outcome of the joint minimum test, including the unresolved case. | `jointMinimum_iff`, `jointMinimum_negated_iff`, `jointMinimum_pending_iff` |
| Distinguish a tradeoff from a lighter viable alternative and from missing information on impact or feasibility. | `tradeoff_iff`, `split_minima`, `alternatives`, `comparison_tests` |
| An unknown medium remains unresolved. Integrity, lawful processing and access and retention safeguards each affect the post-execution review. | `execution_safeguards` |
| Even a lighter measure needs authority, preservation capability, planned review and safeguards, and must exclude unrelated flags in this example. | `proposal_safeguards` |
| Eligibility during litigation does not settle urgency, a pre-action application or the forum for pre-action preservation. | `preservation_routes` |

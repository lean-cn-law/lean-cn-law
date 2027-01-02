# Does protecting algorithmic evidence cut costs? What does declining a safeguard show?

A platform objects to exporting a scoring database that includes other people’s records. Can the court preserve the disputed inputs, deployed model and call history, then arrange comparison in an isolated environment? Check that the same evidence can be secured. Compare the effects on the holder and on the people concerned separately. Even if both improve, refusal to produce and a purpose to obstruct use require separate findings.

[Lean proofs](../../../../CnLaw/Findings/ProtectedAlgorithmProof.lean) · [Candidate for review](../../../../data/defect_findings/protected-algorithm-proof.json) · [中文](../../../mapping/cross-department/protected-algorithm-proof.md)

## What must survive and who can see it?

Consider existing electronic files during litigation. Each list concerns one party, one file and one disputed issue. Identify the version, input row, decision time, necessary parameters and links between them. If removing other rows changes batch normalisation or ranking, a screenshot of one row cannot replace a verifiable batch. One option is to seal the original, prepare a limited working copy, verify versions and provide controlled access for challenge. A new counterfactual run is separate work. A report may never have existed.

- [Civil Procedure Law](https://ipc.court.gov.cn/zh-cn/news/view-6231.html), revised in 2023 and effective 1 January 2024. The existing article 84 model checks risk of loss or subsequent difficulty of collection and the procedural conditions for in-suit preservation. Eligibility does not establish that the court acted. Article 71 protects confidentiality and the opportunity to challenge evidence.
- [Civil Evidence Provisions](https://www.court.gov.cn/zixun/xiangqing/212721.html), revised in 2019 and effective 1 May 2020. Articles 26–27 address security for possible losses, copying, appraisal, inspection and the least impact on the holder consistent with effective preservation. Articles 34, 47 and 99 distinguish non-public examination, use of appraisal materials and the application of documentary rules to electronic data. See also points 4–5 of the [commissioned appraisal guidance](https://www.court.gov.cn/fabu/xiangqing/247691.html), effective 1 September 2020. Both parties can participate here and neither has waived examination. Special cases such as service by publication are outside the example.
- [IP Evidence Provisions](https://www.court.gov.cn/fabu/xiangqing/272241.html), effective 18 November 2020. Articles 11–14, 17 and 24–26 address preservation, objections, production and confidentiality. For confidential commercial material, impose safeguards before access through agreements, undertakings or court directions. A requested restriction on recipients must be granted if found necessary. Article 21 of the [trade secret interpretation](https://www.court.gov.cn/fabu/xiangqing/254751.html), effective 12 September 2020, separately addresses written requests by parties or outsiders. A confidentiality order here refers to the relevant judicial direction. An ordinary personal information case needs its own legal basis.
- [Data Security Law](https://www.cac.gov.cn/2021-06/11/c_1624994566919140.htm), effective 1 September 2021, articles 27 and 38 cover security throughout processing, official powers and confidentiality. [Personal Information Protection Law](https://www.cac.gov.cn/2021-08/20/c_1631050028355286.htm), effective 1 November 2021, articles 6, 13, 34 and 51 address individual impact, lawful grounds, official powers and safeguards. Check necessity and authority for each actor. De-identified records may still be identifiable with other information. Sensitive information, sector restrictions and cross-border transfers need separate review.
- Points 17–18 of the [Supreme People’s Court opinion on AI disputes](https://www.court.gov.cn/zixun/xiangqing/511101.html), published 7 September 2026, address timely review of preservation requests, unjustified refusal and data integrity. The model treats this as judicial guidance and retains the article 95 burden requirement.

## Three ways of meeting the same objective

These are hypothetical quotes in common units. Preservation includes setup, downtime, per-batch capture and any appraisal used to secure the evidence. Later costs cover only additional verification, audit or appraisal. Assume that the baseline can itself protect the material lawfully. Unknown costs must not be entered as zero.

| Method | Setup and downtime | Per batch | Later | Capture at 10 batches | Total at 10 | When does it save money? |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Ordinary capture | 2 | 4 | 8 | 42 | 50 | Baseline |
| Order restricting use | 6 | 4 | 2 | 46 | 48 | Capture costs 4 more, total 2 less. Avoiding more than 4 additional downtime units also saves at capture |
| Restricted recipients and fields | 12 | 2 | 22 | 32 | 54 | Capture from 6 batches, total from 13 |
| Isolated appraisal | 20 | 1 | 30 | 30 | 60 | Capture from 7 batches, total from 14 |

`breakEven` compares per-batch savings with extra fixed expense. `reversal` identifies when later costs reverse initial savings. `threeSchedules` and `orderAvoidingShutdown` cover all natural batch counts. No method guarantees savings by name. The figures do not allocate advances, security or final liability for fees.

### Can both effects be minimised?

Assume two options pass preliminary review and preserve the same evidence. Restricted disclosure ranks 1 for impact on the holder and 3 for impact on other people. Isolated appraisal ranks 2 and 1. Lower is better within each column. The former may occupy production equipment for less time while exposing more fields to outsiders. The latter keeps data on site but ties up equipment.

`noCommonMinimum` establishes that opposite strict rankings exactly characterise the absence of a common minimum between two options. A tie on one dimension allows the better option on the other to minimise both. By `thirdOption`, an additional option must match or beat both previous minima to achieve both objectives. Consider retaining the original locally, limiting copied fields and scheduling access. The two rules can concern different actors, stages and options. Only overlapping decisions raise this comparison. The example establishes no statutory contradiction.

## What does declining a safeguard add?

`requiredTogether` checks initial lawfulness, reliable capture, feasibility, a later opportunity to challenge the evidence and all relevant risks in one arrangement. A risk ruled out as irrelevant satisfies that check. Unresolved facts remain open. These are assumptions for assessing an end-to-end proposal. They should not delay urgent capture that can proceed immediately.

| Objection | Arrangement to examine | Counterexample |
| --- | --- | --- |
| Trade secret | Bind recipients and restrict uses before access, inventory copies | A subcontractor can still export data or the environment remains unverified |
| Data security | Isolate the environment, constrain export and log access | Unverified boundary or a bare conclusion with no way to check input and version |
| Third-party information | Limit recipients and fields, preserve links through controlled mapping | Re-identification remains possible or redaction prevents checking rank |

Every arrangement faces all three checks. Three mutually exclusive offers, each with a gap, need not include a single adequate offer (`cannotPool`). Savings cannot cure loss of essential information or the denial of later examination (`cheapYetUnusable`). Isolation limits the environment and recipients.

1. **Availability.** A workable route explained in time rebuts a claim that none was communicated. Acceptance, rejection and silence are all possible (`routeRebuttal`, `availableButNotRefused`). An empty list says nothing about unlisted possibilities.
2. **Conduct.** Knowing rejection adds a fact. Examine the record of explanations, changing grounds, ability to comply, equivalent delivery, selective deletion of call records and related instructions. A link to preventing the opponent from using specific evidence can strengthen an inference of purpose. Equivalent delivery or another valid reason can weaken it. No statutory count, weight or probability is assumed.
3. **Permitted consequences.** Article 95 concerns control, refusal, absence of good cause, the burden and the adverse content alleged. In IP cases article 12 calls for effective capture with minimal disruption to operations and damage to value. Article 13 separately requires a link between refusal and failed preservation. Article 14 concerns interference after preservation, article 25 the matter to be proved following a lawful production requirement. The separate IP function covers only the refusal branch of article 13. It is not applied to ordinary cases.
4. **Unresolved purpose.** Article 48(2) refers to [Civil Procedure Interpretation](https://ipc.court.gov.cn/zh-cn/news/view-6228.html) article 113, as revised with effect from 10 April 2022. Check control and possession at the relevant time, purpose to obstruct use, destruction or other disabling conduct and the particular fact alleged. Refusal and destruction may occur in sequence. Check control separately at the time of the production request and of the disabling act. Later loss of control cannot erase earlier control (`lostControl`). Even rejecting all three viable arrangements can leave purpose open (`allDeclined`). Replacing proof of purpose with rejection adds permission exactly when every other element is established, rejection qualifies and purpose is unresolved or refuted (`overreach`). Exercise of discretion, causation and liability remain separate.

## Cases used to test the assumptions

| Source | What happened | Limit |
| --- | --- | --- |
| [SPC IP civil appeal 111 (2022)](https://ipc.court.gov.cn/zh-cn/news/view-5827.html) | Despite safeguards and repeated explanations, the companies withheld verifiable sales records. Paper review could not readily establish completeness. The appellate court upheld an obstruction finding | Work and cost estimates came from a party. They do not measure savings |
| [SPC IP civil appeal 1164 (2020)](https://ipc.court.gov.cn/zh-cn/news/view-1408.html) | The holder refused copying files from the inspected computers. The parties agreed to sample five terminals. Servers were checked and screenshots signed | Limited capture retained some evidence. A sample may miss the disputed transaction |
| [Nanjing civil first instance 2523 (2018)](https://ipc.court.gov.cn/zh-cn/news/view-1835.html) | Defendants would allow only the court and appraiser to see code. The claimant offered confidentiality but sought to verify versions. Appraisal stopped | Used solely for first-instance procedure, with no inference about the final disposition |
| [SPC IP civil appeal 1592 (2022)](https://ipc.court.gov.cn/zh-cn/news/view-4657.html) | Conflicting accounts of software, an unreliable demonstration and repeated refusals of inspection and production of development records. Sales materials were separately sought under confidentiality | Consider the entire record. Keep the two requests distinct |
| [SPC IP civil appeal 21 (2019)](https://ipc.court.gov.cn/zh-cn/news/view-3293.html) | A request to stop opening a disk was followed by actual inspection showing serious scratches. Further evidence left destruction or concealment unproved | An objection and technical failure do not establish intentional interference |
| [Guangdong High Court case 4, Tian v property manager](https://www.gdcourts.gov.cn/gsxx/quanweifabu/anlihuicui/content/mpost_1388509.html) | The court assessed residual fields after masking and found no identification of a specific individual | An analogy on identification risk only. Posting a judgment differs from judicial collection |

The cases test individual assumptions without retroactive application of later rules. No decision was verified comparing net costs of all three algorithmic evidence options and inferring purpose on that basis.

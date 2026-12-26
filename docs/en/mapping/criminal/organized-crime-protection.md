## Who implements concurrent protective measures and who may receive protection?

[PRC Anti-Organized Crime Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_585ed2375e814e0e89d604acc1e25918.html), arts. 62–64 (`cn_08_003`, adopted 2021-12-24, effective 2022-05-01). The [NPC catalogue](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=29) lists the 2021 enactment.

Module `CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.ProtectionMeasures`, namespace `CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.ProtectionMeasures`. The review covers multiple measures in one plan and matches each family link to a specific official.

| Provision and projection | Test | Theorem |
| --- | --- | --- |
| 62(1), first sentence, `policeProjection` | Police must execute both a contact ban and special personal and residential protection when selected under items 3 and 4 of art. 61. Correct execution of one cannot cure a failure on the other. | `gap_iff`, `no_gap_iff` |
| 62(1), second sentence, `identityProjection` | For an identity change under item 5, the State Council public security department must both approve and organize implementation. Approval alone leaves unverified implementation unresolved. | `organization_decisive`, `approval_pending` |
| 62(1), concurrent measures | With the art. 61 trigger established and items 3–5 all used, including an identity change, the plan combines the negations of the three individual competence results from `OrganizedCrimeOfficialLiabilityAndCooperation`. | `concurrent_eq_individual` |
| 62(2), `assistanceProjection` | Relevant entities and individuals must cooperate when police, procuratorates or courts lawfully take measures. With relevance established and cooperation absent, unverified lawful adoption leaves the gap pending. If lawful adoption is ruled out, the party is unrelated or cooperation is established, there is no gap under this paragraph. | `assistance_gap_iff`, `assistance_no_gap_iff`, `adoption_unresolved` |
| 63, `referenceProjection` | Witness protection rules may apply by reference to a cooperating perpetrator whose assistance materially helps solve the case or establish its facts. | `reference_iff`, `reference_excluded_iff` |
| 64, `staffProjection` | Law enforcement or judicial personnel handling the case and their close relatives may receive personal protection, contact bans or other measures. A link to one official cannot borrow another official’s case assignment. | `staff_iff`, `staff_excluded_iff` |
| 63 and 64, same person | Either ground suffices. Excluding both requires a negative result under art. 63 and an exhaustive search in which every link fails under art. 64. An incomplete search leaves the result pending unless a ground is established. | `available_iff`, `exhausted_iff`, `incomplete_pending` |

For example, suppose art. 63 is ruled out. A handles the case but has no qualifying link to the applicant. B is a judicial officer and a close relative of the applicant but does not handle the case. If the search is complete, neither ground applies. If more links may exist, the result remains pending. If B also handles the case, art. 64 supplies a ground even before the search ends.

Verify significance, kinship, statutory basis and lawfulness separately. Neither permission compels a measure. A measure named in art. 64 does not by its name establish an art. 61 basis. A negative gap result includes inapplicability and cannot establish overall legality. Check lawful adoption independently of the original model’s competence result.

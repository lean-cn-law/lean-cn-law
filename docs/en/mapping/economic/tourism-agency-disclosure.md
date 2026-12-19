## Travel agency duties from online sales to notices during a trip

Module `CnLaw.Semantics.Economic.Tourism.AgencyDisclosure`, namespace `CnLaw.Semantics.Tourism.AgencyDisclosure`.

The [Tourism Law of the People’s Republic of China](https://lyfw.mct.gov.cn/site/special/details?id=1599) (`cn_05_045`) follows the [second amendment effective 2018-10-26](https://www.guide.gov.cn/zwgk/fdzdgknr/flfg/gjfg/content_595519). On 2026-12-19 the cited passages matched the pinned mirror `lexifina/china-law@8cfb75cf/法律/旅游法`. The [decision amending fifteen laws on 2026-11-06](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html) did not include this law. A search of public records after 2026-08-28 found no later adopted edition.

| Provision | Facts and results | Proofs |
| --- | --- | --- |
| 48(1) | For online travel agency business, a licence alone does not suffice. Missing or inconspicuous licence information on the homepage still fails the display requirement. | `online_display_defect` |
| 48(2) | A website publishing tourism business information must ensure truth and accuracy. Even a publisher without online agency sales can fail this test. | `website_accuracy_check`, `publishing_without_online_sales` |
| 57 | Organizing and arranging the activity together trigger the duty to contract with the tourist. Concluding the contract clears the omission while preserving the trigger. | `tour_contract_trigger` |
| 59 | Check the agency’s first delivery of the itinerary to the tourist. At offsets −1, 0 and +1 from the start, only −1 is timely. Confirmed non-delivery differs from missing evidence. | `itinerary_strict_order`, `itinerary_start_boundary`, `itinerary_absence_evidence` |
| 60(1) | A delegated package sale through another agency and conclusion of the corresponding contract require basic details of both agencies. Missing either suffices for an omission. | `agency_pair_clear`, `agency_pair_omission` |
| 60(2)–(3) | Lawful delegation of reception requires the local agency’s basic details in the package contract. Arranging guide services requires a fee entry. One entry may be missing while the other is present. Unknown entries remain pending when required. | `local_and_guide_entries`, `unrecorded_service_evidence` |
| 61 | The agency must remind group tourists to take out personal accident insurance as prescribed. A signed contract can coexist with a missing reminder. Actual insurance coverage is a separate question. | `group_prompt_evidence`, `signed_tour_prompt_still_due` |
| 62(1) | At package contracting, check unsuitability, safety precautions, lawful liability relief, destination rules and customs including religious taboos and activities discouraged under Chinese law, and other statutory disclosures. A known omission survives uncertainty in another category. | `signing_notice_complete`, `signing_notice_missing` |
| 62(2) | When a listed matter arises during performance, the agency must inform the tourist even after complete disclosure at signing. Silence about a safety matter then counts as an omission. | `renewed_notice_omission` |
| 48, 57, 59–62 | A wrong actor, uncertain scope or conflicting evidence leaves each assessment unresolved. | `disclosure_scope_pending` |
| 62(1)–(2) | If the same contract is reported as never concluded yet a matter is confirmed during performance, both stages remain unresolved. | `conflicting_performance_records` |

**Reading the results**

Article 48(1) reports two separate deficiencies and Article 59 reports timeliness. Other checks pair the duty trigger with a triggered but unfulfilled duty. A negative second result may simply reflect an absent trigger. The reviewer supplies actor, scope and consistency in the first input and marks conflicts unresolved. Lawfulness of delegation in Article 60(2) is external. Article 62(1) item 4 remains open and item 5 depends on applicable rules. An empty category counts as complete only after confirming that nothing applies.

Only the first sentence of Article 59 is tested. Assess at or after departure using signed integer offsets at a common precision. Same-day records without a known order supply insufficient evidence. The itinerary’s contractual status, written terms under Article 58 and delegation conditions under Article 69 are outside this check. The examples test misreadings and establish no legislative defect.

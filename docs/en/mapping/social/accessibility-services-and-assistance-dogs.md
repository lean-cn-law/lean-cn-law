## Accessible care, service venues and travel with service dogs

Articles 44–46 of the [Law on Building Accessible Environments](https://gxca.miit.gov.cn/zwgk/zcwj/flfg/art/2024/art_340a68cb6a8e45ae81c121630dd37346.html), effective on 1 September 2023 under [Presidential Order No. 6](https://legalinfo.moj.gov.cn/pub/sfbzhfx/ttzdxw/202306/t20230629_481641.html). Article 45 tests whether conduct matches an encouragement. The other tests concern gaps in specified duties.

Module and theorem prefix `CnLaw.Semantics.Social.AccessibleServices.ServicesAndAssistanceDogs`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 44(1) | A medical or health institution fails to facilitate care for a person with a disability or an older person, or its help is unsuited to the service. | `visit_gap_iff`, `visit_gap_excluded` |
| Art. 44(2) | Check accessible equipment and the particular service separately. Equipment remains relevant even when that particular service is outside the institution’s duties. | `care_gap_iff`, `care_gap_excluded` |
| Art. 44 | Test equipment without accessible service and uncertain suitability of help. Check the two paragraph references. | `equipment_and_service`, `health_sources` |
| Art. 45(1) | Check whether assistive devices, guidance or other accessible services fit the venue’s services and the encouragement in this paragraph. | `support_iff`, `support_excluded` |
| Art. 45(2) | The encouragement covers a postal or courier enterprise collecting items for dispatch at the door of a person with a disability or an older person with limited mobility. Limited mobility applies to both groups. | `pickup_iff`, `pickup_excluded` |
| Art. 45 | Distinguish delivery from collection for dispatch. Leave limited mobility open if unknown. Check both references. | `delivery_is_not_pickup`, `support_sources` |
| Art. 46(1) | For a person with a disability accompanied by a service dog, match the operator to the public place, transport facility or public transport vehicle before checking for a gap in assistance. | `operator_gap_iff`, `operator_gap_excluded` |
| Art. 46(2) | Check the handler against applicable national rules, conspicuous identification gear for the dog and necessary protective measures in a covered setting. | `handler_gap_iff`, `handler_gap_excluded` |
| Art. 46 | An operator gap implies a covered setting. A handler gap still depends on the three precautions. Use a hearing dog to test gaps, mismatched roles and uncertain dog status. Check both references. | `operator_gap_implies_setting`, `hearing_dog_two_duties`, `dog_sources` |

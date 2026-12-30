---

## Who provides which services under Articles 34–36 of the Public Library Law?

The [Public Library Law](https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202012/t20201204_905426.html) took effect on 1 January 2018. The model uses the [26 October 2018 amendment](https://swj.beijing.gov.cn/swdt/tzgg/201912/t20191218_1276859.html). Each gap concerns a particular library and service and does not decide liability.

Module and theorem prefix `CnLaw.Semantics.Administrative.PublicLibrary.ReadingAndTargetedServices`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 34(1) | Government-established public libraries must provide a children’s reading area and suitable professional staff, offer reading guidance and social education, and support relevant extracurricular activities at schools. | `children_gap_iff`, `children_gap_excluded` |
| Art. 34(1) | Areas with the necessary conditions may establish a separate children’s library. This permission does not remedy a missing reading area at the library under review. | `separate_permission_iff`, `no_substitution` |
| Art. 34(1) | Even with all other children’s services in place, support for relevant school activities still matters. | `school_support_matters` |
| Art. 34(2) | Government-established public libraries must consider the needs of older people, persons with disabilities and other groups, actively create suitable conditions and provide appropriate resources, accessible facilities and equipment, services and other required support. | `access_gap_iff`, `access_gap_excluded` |
| Art. 34(2) | Accessible facilities and equipment leave the suitability of services to be checked. Insufficient evidence can leave the question open. | `facilities_alone` |
| Art. 35 | Within their own capacities, government-established public libraries must provide information resources and related advice to state organs drafting laws, regulations or policies or conducting related research. | `consultation_gap_iff`, `consultation_gap_excluded` |
| Art. 35 | Related research alone by a state organ qualifies. Check the advice separately against what the library can provide. | `study_without_drafting` |
| Art. 36 | Public libraries must conduct activities promoting reading for all. A complete absence requires evidence ruling out both listed forms and other qualifying activities. | `promotion_gap_iff`, `promotion_gap_excluded` |
| Art. 36 | The founder of a public library does not affect this test. A book discussion or another qualifying activity rules out complete absence. | `promotion_independent_of_founder`, `open_activity_list` |
| Arts. 34–36 | Verify the edition, article and paragraph for all five passages. | `library_service_sources` |

---

## Local science outreach and services for farmers

Articles 26 and 27 of the [Science and Technology Popularization Law](https://most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/202412/t20241226_192778.html), revised on 25 December 2024 and [effective on promulgation](https://wap.miit.gov.cn/xwfb/szyw/art/2024/art_720e5629484043c3b96ffde00da75ccb.html). Each gap concerns the work of one actor during the period under review.

Module and theorem prefix `CnLaw.Semantics.Social.SciencePopularization.RuralAndUrbanOutreach`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 26(1) | Rural grassroots self-governing organizations assist the local government with outreach reflecting local development needs. The work addresses scientific production and civilized, healthy living, draws on local institutions and aims to improve farmers’ scientific and cultural literacy. | `rural_gap_iff`, `rural_gap_excluded` |
| Art. 26(1) | Covering only scientific production over the review period leaves a gap in work on civilized, healthy living. | `production_alone` |
| Art. 26(2) | Rural economic organizations, agricultural research and technology extension institutions, farmer training institutions, rural technical associations and societies, science and technology commissioners and other covered actors are assessed separately. | `provider_iff`, `provider_excluded` |
| Art. 26(2) | An individual commissioner can qualify. Other grounds for covering an unlisted actor need evidence. | `open_provider_list` |
| Art. 26(2) | Check farmer training and agricultural science and technology services separately. Outreach to farmers must also link to promotion of advanced and suitable technology and the transfer and application of scientific and technological results. | `service_gap_iff`, `service_gap_excluded` |
| Art. 26(2) | After training, distinguish missing services, uncertain service records and a missing link to the transfer and application of results. | `training_without_service` |
| Art. 26(1) and (2) | In the same project, the self-governing organization’s assistance may be complete while a commissioner still omits farmer training. | `independent_roles` |
| Art. 27 | Urban grassroots self-governing organizations assist the local government by using local resources, addressing residents’ needs, conducting outreach, improving the science outreach functions of integrated community service facilities and raising service quality and standards. | `urban_gap_iff`, `urban_gap_excluded` |
| Art. 27 | Holding an event leaves facility functions and actual use of local resources to be checked. | `activity_without_facilities` |
| Arts. 26 and 27 | Check the edition and provision references for all three passages. | `outreach_sources` |

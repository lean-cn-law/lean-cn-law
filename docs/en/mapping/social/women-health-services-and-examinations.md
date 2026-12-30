## Women’s health services and examinations arranged by employers

Articles 30 and 31 of the [Law on the Protection of Women’s Rights and Interests](https://gzca.miit.gov.cn/zwgk/zcwj/zcfg/art/2022/art_47b4c78a8f52484587e1b198c52fa909.html), revised on 30 October 2022 and effective on 1 January 2023 under [Presidential Order No. 122](https://www.12371.cn/2022/10/30/ARTI1667123252677297.shtml). Article 31(2) concerns encouragement. Other tests identify gaps in specified work.

Module and theorem prefix `CnLaw.Semantics.Social.WomenPersonalRights.HealthServicesAndExaminations`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 30(1) | Check for gaps in the national women’s health system, access to basic medical and health services, and prevention, screening, diagnosis and treatment of common or frequently occurring diseases. | `system_gap_iff`, `system_gap_excluded` |
| Art. 30(2) | For each of menstruation, pregnancy, childbirth, breastfeeding and menopause, check health education, health care, disease prevention and control, and measures needed to meet the needs of that stage. | `stage_gap_iff`, `stage_gap_excluded` |
| Art. 30(2) | Check mental health support for women in need independently of the stage inquiry. | `mental_support_gap_iff`, `mental_support_gap_excluded` |
| Art. 30 | Test needs outside the five stages, missing disease control at menopause and missing screening. Check both paragraph references. | `needs_beyond_stages`, `state_sources` |
| Art. 31(1) | For a local government at county level or above, check establishment of a maternal and child health institution, care for women and services to prevent and control common diseases. | `local_gap_iff`, `local_gap_excluded` |
| Art. 31(2) | Check lawful participation by social actors together with safe products or services that meet diverse needs. Volunteering need not involve a donation. | `project_iff`, `project_excluded`, `volunteering_without_donation` |
| Art. 31(3) | Check whether the employer has arranged the gynecological and breast examinations due for its female employee and any further examinations her specific needs require. If none are required, further arrangements do not affect the result. | `exam_gap_iff`, `exam_gap_excluded`, `no_extra_item` |
| Art. 31 | Test a missing employer arrangement despite complete local services, uncertainty about timing or need, and the three paragraph references. | `services_do_not_replace_exams`, `provision_sources` |

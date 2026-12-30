## Duties in childbirth and care for mothers and infants

Articles 21 and 24 of the [Maternal and Infant Health Care Law](https://wsjk.ln.gov.cn/wsjk/zfxxgk/fdzdgknr/lzyj/fl/2025102214523931942/index.shtml), amended on 4 November 2017 by the [decision effective on 5 November 2017](https://kjs.mof.gov.cn/gongzuodongtai/201711/t20171106_2744313.htm). Check professional duties, guidance after childbirth, care due for one infant and progress on institutional services separately.

Module and theorem prefix `CnLaw.Semantics.Social.MaternalInfantHealth.DeliveryAndInfantServices`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 21 | Check each physician or midwifery worker’s assigned duties, compliance with procedures, improvements in skills and service quality, and measures to prevent and reduce birth injuries. | `delivery_gap_iff`, `delivery_gap_excluded` |
| Art. 21 | Check either role alone, work outside the assigned duties, unknown compliance and a failure to improve service quality alone. Verify the source. | `separate_professional_roles`, `delivery_source` |
| Art. 24(1) | Check guidance by the medical or health care institution for a woman after childbirth on child care, proper nutrition and breastfeeding. | `guidance_gap_iff`, `guidance_gap_excluded` |
| Art. 24(2) | Check which physical examinations and immunizations are due from the institution for this infant. If immunization is not due, its recorded status cannot change this assessment. | `infant_gap_iff`, `infant_gap_excluded`, `vaccination_not_due` |
| Art. 24(2) | Assess progress against stage-specific requirements for newborn screening, prevention and control of frequently occurring and common infant diseases, and other applicable services. | `progress_gap_iff`, `progress_gap_excluded` |
| Art. 24 | Test independent gaps in guidance, care due for one infant and work at the institution level. Verify the two paragraph references. | `care_and_guidance_diverge`, `infant_and_program_diverge`, `service_sources` |

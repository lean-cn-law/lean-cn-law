---

## School sports grounds, insurance and injury risk prevention

Articles 32 and 33 of the [Sports Law](https://www.sport.gov.cn/n10503/c24405484/content.html) follow the revision of 24 June 2022, [effective on 1 January 2023](https://www.12371.cn/2022/06/24/ARTI1656076255262887.shtml). See the [equipment case](../../topics/administrative/sports-school-facilities-safety.md).

Module and theorem prefix `CnLaw.Semantics.Administrative.Sports.SchoolSafety`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 32(1) | Schools must provide sports grounds, facilities and equipment in accordance with applicable national standards. Confirmed nonconformity in any category establishes a provision gap. | `provision_gap_iff` |
| Art. 32(1) | Schools must inspect and maintain the items regularly. Compliant provision can coexist with a failure to inspect or maintain. | `upkeep_gap_iff`, `compliant_setup_only` |
| Art. 32(1) | The renewal gap requires that the time for renewal has arrived and timely renewal was missed. If the timing is unresolved and no renewal has occurred, the finding remains unresolved. | `renewal_gap_iff`, `renewal_boundary` |
| Art. 32(2) | School sports grounds must meet sporting needs. Failure to meet those needs, arbitrary occupation or diversion to other uses can each establish a gap. | `use_gap_iff`, `use_gap_excluded` |
| Art. 32(2) | Meeting sporting needs cannot cure a confirmed misuse. If diversion is unresolved and other conditions are met, the result remains unresolved. | `use_is_independent` |
| Art. 33(1) | The state is responsible for establishing and improving the accident insurance system for student sports. Its existence alone does not settle its adequacy. | `mechanism_gap_iff` |
| Art. 33(2) | Check the education authority and the school separately for safety management and injury risk prevention and control in school sports. A confirmed omission of either duty is a gap. | `prevention_gap_iff`, `prevention_gap_excluded` |
| Art. 33(2) | A sound national insurance system cannot substitute for the school’s or education authority’s work. Identify the actor and check that the activity is within scope. | `insurance_not_prevention`, `actor_and_activity_limits` |
| Art. 32(1) | Pin the edition and paragraphs on provision, use, insurance and school sports safety. | `school_sport_sources` |

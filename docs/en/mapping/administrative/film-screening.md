---

## Film Industry Promotion Law · Co-productions, annual programming and advertising

The [PRC Film Industry Promotion Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_650c3a9a9dc348c8ac10287998a3c03e.html)
(`cn_04_062`) was adopted and promulgated on 2016-11-07 and took effect on 2017-03-01 under Article 60.
The [screening module](../../../../CnLaw/Semantics/Administrative/FilmIndustry/Screening.lean)
uses `CnLaw.Semantics.FilmIndustry.Screening`. The inquiry concerns a cinema subject to this edition.

| Provision | Scope of the check | Proofs |
|---|---|---|
| Art. 14(2) | Given a verified co-production and approval, credit under the deeming rule requires the applicable proportions for creative work, funding, revenue distribution and any other applicable criteria. | `deemed_iff` |
| Art. 29(1) | All times use the same exact unit. Missing records, a zero annual total or components exceeding the total leave the quota unresolved. | `invalid_record`, `quota_pass_iff`, `quota_fail_iff` |
| Arts. 14(2) and 29(1) | With all other proportions satisfied, the revenue finding determines the quota result exactly when the co-production takes credited time from below the threshold to or above it. The number and timing of screenings require separate findings of reasonableness. | `revenue_pivotal`, `annual_iff` |
| Arts. 32(2) and 51(2) | Advertising after the announced start and before the end of the film triggers a warning and a correction order by the county government's film authority. A fine additionally requires serious circumstances. | `ad_breach_iff`, `response_iff`, `agrees_with_cinema_ads` |

**Synthetic annual records.** All films except one co-production are classified, yielding 200 credited time units. The annual total already includes the co-production's one unit. Only the deeming rule can add that unit to the numerator here. Compare three times credited time with twice the annual total to avoid rounding.

| Annual total | No credit | Credit unresolved | Credit granted |
|---:|---|---|---|
| 300 | Pass | Pass | Pass |
| 301 | Fail | Unresolved | Pass |
| 302 | Fail | Fail | Fail |

At 300 the known time meets the two-thirds floor exactly. Unreasonable time slots still defeat overall compliance with Article 29(1). Verify time records, approval and applicable criteria externally. Unknown criteria remain unresolved. Other routes to credit or multiple unclassified films require further evidence or a richer breakdown. [Article 44 of the Film Administration Regulations](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0e87f4b5e0a747738de0b419e8ba75f8.html) also uses two thirds. The model leaves the scope of screening entities and domestic films under that provision separate.

**Synthetic advertising record.** A cinema announces a 19:00 start, shows an ad at 19:02 and screens the film from 19:05 to 21:00. At 19:02 the warning and correction order already apply. While severity is unknown, a CNY 10,000 proposal remains unresolved. For a serious breach both 1,000,000 and 5,000,000 fen pass, while 0, 999,999 and 5,000,001 fail. With fully known facts the result agrees with the [existing ad fine model](../../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean). An observation at one instant cannot rule out other violations. Unknown timing stays unresolved. Annual shortfalls do not feed this advertising rule. Relief, competing sanctions and case-specific discretion remain outside scope.

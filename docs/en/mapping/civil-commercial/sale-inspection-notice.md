## Civil Code Article 621 — Is notice timely merely because the outer limit has not expired?

The [sale inspection model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/SaleInspectionPeriod.lean) now preserves uncertainty when evidence is missing. It uses [Civil Code Articles 620–623](https://www.court.gov.cn/zixun/xiangqing/233181.html) (adopted 28 May 2020) and [Article 12 of the Supreme People's Court interpretation on sales contracts](https://cicc.court.gov.cn/html/1/380/385/12840.html) (2020 revision). Both versions took effect on 1 January 2021.

In the earlier examples with notice on day 829 or 830, the model now specifies discovery or constructive discovery on the notice date and a one-day reasonable period. The outer limit alone cannot establish timely notice when the necessary facts are missing.

Assume no agreed inspection period applies. The seller neither knew nor should have known of the defect. The buyer received the goods on day 0 and gave notice on day 100, within the outer limit. The durations below are hypothetical findings in an individual case.

| Actual or constructive discovery | Reasonable period | Model result |
| --- | --- | --- |
| Day 10 | 89 days | Late, deemed conforming |
| Day 10 | 90 days | Timely on the last day |
| Day 10 | Unknown | Undetermined |
| Unknown | 90 days | Undetermined |

- `art621_timely_iff` and `art621_missing_reasonable_facts` cover known and missing facts. `art621_reasonable_notice_concrete` provides contrasting examples.
- `art621_outer_limit_basis` distinguishes the two-year limit from a warranty period even when both are represented by 730 days.
- `art621_outer_limit_exceeded` and `art621_warranty_overrides_two_year_cap` distinguish an expired outer limit from notice within a warranty. A warranty replaces the two-year cap. The reasonable period from discovery still matters.
- `art621_agreed_notice_interval`, `art622_too_short_agreed_period_only_binds_apparent` and `art621_seller_bad_faith_always_unrestricted` cover applicable agreements, latent defects under an overly short agreement and the exception for seller knowledge.

This model correction retains the existing 730-day approximation for two years. Reasonableness, discovery, adequacy of the agreed period and seller knowledge require external findings. An absent notice day means an established failure to notify. Missing records alone do not establish that fact. The signed receipt presumption only concerns quantity and apparent defects.

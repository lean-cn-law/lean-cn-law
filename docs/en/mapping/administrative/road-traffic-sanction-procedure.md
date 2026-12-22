## Road traffic sanctions, on-the-spot procedures and detention authority

Module `CnLaw.Semantics.Administrative.RoadTraffic.SanctionProcedure`, namespace `CnLaw.Semantics.Administrative.RoadTraffic.SanctionProcedure`.

[Road Traffic Safety Law of the People’s Republic of China](https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html) (`cn_04_044`), third amendment effective 2021-04-29.

| Provision | Conditions and results checked | Proof |
| --- | --- | --- |
| 98(1) | For a confirmed owner or manager, check the original failure to insure. Obtaining compliant coverage ends the basis for holding the vehicle. The fine still uses 2 times the premium due for the minimum liability limit. With an established breach and an unknown premium, the basis for holding the vehicle is absent, present or undetermined according to whether coverage is confirmed, denied or unknown. The amount remains open in all three cases. | `insurance_cure_split` |
| 99(1) item 6, (2) | Forcing passage in violation of traffic controls must coincide with ignoring efforts to dissuade the person. The traffic authority imposes a fine of 200 to 2000 yuan. Additional detention is discretionary up to 15 days. A proposal of 16 days fails independently of the fine range. | `passage_elements`, `passage_fine_and_custody` |
| 108(2) | For a fined pedestrian, passenger or non-motor vehicle driver, this collection route requires no objection. An objection blocks collection under this paragraph even when the officer and amount satisfy Article 107. | `traffic_collection_objection`, `decision_without_collection` |
| 110(2) | For a violator required to appear before the traffic authority, day 15 is timely. On day 16 continued nonappearance is overdue, but an unresolved justification leaves revocation open. Even with an unknown day, confirmed appearance rules out current nonappearance. | `appearance_limit_and_excuse`, `appearance_clock_missing` |
| 111 and 99(1) item 6, (2) | County or city public security bureaus, public security sub-bureaus and equivalent county-level public security organs decide detention. Even when 15 days passes the substantive check, an unverified authority leaves the combined assessment open while preserving the fine and detention checks. | `custody_authority_separate` |

Article 98 reuses the vehicle hold check. A zero premium and a zero proposed fine satisfy the arithmetic alone. Article 107 uses the existing decision rule for a fine alone. A missing or zero amount remains unresolved. Articles 98, 108 and 111 leave unverified roles open. Receipt-based refusal is a separate question under Article 108(3).

Amounts use integer fen. Bounds are inclusive. Detention proposals use positive whole days. For Article 110, counting rules, extensions and expiry are resolved externally. The check addresses the current failure to appear only. It does not determine prior delay, actual penalties or territorial jurisdiction.

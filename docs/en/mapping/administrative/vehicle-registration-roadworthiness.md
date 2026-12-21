## Does an inspection waiver at registration carry over to periodic inspections?

Module `CnLaw.Semantics.Administrative.VehicleRegistration.Roadworthiness`, namespace `CnLaw.Semantics.Administrative.VehicleRegistration.Roadworthiness`.

The [Road Traffic Safety Law of the People’s Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_79dc72ea621f4a9b8adec327abf5d0e1.html) (`cn_04_044`) was amended for the third time on 2021-04-29. The [amending decision](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/ggjgs/art/2023/art_655fd17913dd49aab919b09fbca2c795.html) took effect upon promulgation. On 2026-12-19 the quoted passages matched the pinned mirror `lexifina/china-law@8cfb75cf/法律/道路交通安全法`.

The waiver applies only at application. Once registered and driven on the road, the same vehicle remains subject to periodic inspections.

| Provision | Conditions, effects and limits | Theorems |
| --- | --- | --- |
| 8(1) | An unregistered vehicle needed temporarily on the road requires a temporary permit. Obtaining it resolves the shortfall while the requirement still applies. | `temporary_permit_trigger`, `temporary_permit_missing` |
| 9(2) | The public security traffic authority has 5 working days from acceptance to complete its review. The limit is inclusive. Counts of 4 and 5 are timely, 6 is late and an unknown count remains unresolved. | `registration_review_window`, `registration_review_unknown` |
| 10(1) | Inspection at application is waived only for a new vehicle of the relevant model made by a producer recognized by the national motor vehicle product authority under national safety standards, with a passing factory inspection and a certificate. With the other conditions met, a missing certificate requires inspection. Uncertain certification leaves the result open. | `registration_exemption_iff`, `registration_inspection_required` |
| 11(2) | A properly mounted plate must also be legible and intact. A damaged, incomplete plate fails this check even when properly mounted. Intent is outside the test. | `motor_plate_compliance` |
| 13(1) | Registered vehicles used on public roads require periodic inspection, even after a waiver at registration. Within that scope, presenting the vehicle licence and compulsory third-party liability insurance policy obliges the station to inspect. Both duties hold even if the vehicle arrives on a flatbed or the mode of transport is unknown. If only presentation of the policy is uncertain, the periodic duty stands and the document trigger remains unresolved. | `periodic_vehicle_scope`, `inspection_station_trigger`, `exempt_new_car_later_inspection` |
| 14(3) | Reaching the scrapping threshold bars road use. Actual road use is a separate fact needed for prohibited conduct. Registration and a compliant plate cannot override the ban. | `retirement_road_use`, `registered_vehicle_still_barred` |

Only the listed clauses are tested. Article 9 assumes acceptance and completed review. Starting rules and working-day calendars are resolved externally. The model does not time issuance. Article 13 reads the second sentence within the scope of the first. Incomplete documents alone establish no authority to refuse inspection or impose extra conditions. Inspection intervals and scrapping standards require separate checks.

Facts may be established, negated or unresolved. One confirmed negative defeats a conjunction. A single unknown with all other conditions satisfied leaves it unresolved. The model does not decide overall road eligibility, penalties or individual liability.

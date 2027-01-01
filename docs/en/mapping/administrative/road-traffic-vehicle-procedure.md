## When must a vehicle be presented for a registration change?

Module `CnLaw.Semantics.Administrative.RoadTraffic.VehicleProcedure`, namespace `CnLaw.Semantics.Administrative.RoadTraffic.VehicleProcedure`.

[Implementing Regulations for the Road Traffic Safety Law, Chapter II, Section 1, revised 7 October 2017](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_92d27a3736be4585af2357930349374c.html) · [Source text](../../../../corpus/road_traffic_safety_law_impl.md#L21-L121) · [Lean](../../../../CnLaw/Semantics/Administrative/RoadTraffic/VehicleProcedure.lean)

Replacing the engine requires presenting the vehicle and supplying inspection proof. A manufacturer replacing the entire vehicle for a quality problem requires presentation only among these two checks. A move across jurisdictions requires neither extra step under Article 6(2). Common documents are still required in all three cases.

| Article | Conditions checked | Theorems |
| --- | --- | --- |
| 4 | Check the five registration categories. | `registration_exhaustive` |
| 5(1, 3) | Check the owner’s domicile for first issuance and missing inspection proof for a non-exempt class. | `initial_office_iff` · `initial_proof_missing_iff` |
| 6 | Distinguish vehicle presentation, extra inspection proof and local filing. A move across jurisdictions remains a registration change. | `change_requirements` · `change_contrast` · `filing_required_iff` |
| 7(2) | Check vehicle presentation plus identity, transfer proof, registration certificate and vehicle licence. | `transfer_file_iff` |
| 8 | Check the office of registration when the owner mortgages the vehicle. | `mortgage_office_iff` |
| 9 | Locate the notice month two calendar months before mandatory retirement, rejecting underflow. For vehicle loss, check identification and return of the registration certificate. | `notice_exact` · `notice_origin` · `loss_cancellation_iff` |
| 10 | Complete valid papers do not override lawful attachment or seizure by a listed authority. Either bar suffices even if the other is unknown. | `registration_bar_iff` · `on_site_duty_iff` · `seizure_controls` |
| 11 | For replacement, count from receipt, without restarting at file verification. Compare days 15 and 16 and preserve missing elapsed time. | `replacement_deadline` · `replacement_boundary` |
| 12 | Check permission for tax departments and insurers to handle vehicle business at the traffic administration office. | `central_service_iff` |
| 13(1, 3) | Check enlarged rear numbers for listed vehicles and interference with safe driving from markings or ads. | `rear_number_breach_iff` · `marking_breach_iff` |
| 14 | Compare applying the commercial road use qualifier only to passenger vehicles with applying it to every listed class. An in-phase heavy truck outside such use separates the readings. Compare the two unverified candidates (`passengerQualifier`, `allVehiclesQualifier`) only when the rollout applies. For each reading, `recorderScope` distinguishes positive, negative and unresolved results across all 81 inputs. | `recorder_status_iff` · `recorder_qualifier` · `recorder_phase` |
| 15(1) | Check failure by a testing institution to follow national inspection standards. | `test_standard_breach_iff` |
| 16 | Characterize every interval for all five classes at each whole-month anniversary since registration. Intra-month dates are outside the model. Check months 48, 60, 72, 120 and 180 and the next month in each case. Check the separate rule against repeating a passed test for an operating vehicle in the same period. | `interval_range` · `inspection_bands` · `interval_endpoints` · `no_repeat_iff` |
| 17 | Either a record mismatch or missing required insurance proof suffices to refuse a pass for a registered vehicle. Ruling out both does not establish a pass. | `refuse_pass_iff` · `refusal_with_unknown` |
| 18 | Check the four vehicle classes, markings or warning equipment, and the rulemaking authority of the State Council public security department. | `equipment_rule_scope_iff` |

These checks cover selected conditions. Article 16 gives intervals in the 2017 text, not an individual inspection date or the current inspection schedule under later reforms. The two readings of Article 14 are compared without choosing one. Unknown facts remain distinct from negative facts.

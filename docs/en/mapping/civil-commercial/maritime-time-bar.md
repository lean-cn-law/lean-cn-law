## Maritime Law Chapter 14 — Time Bars: Period Types, 90-Day Recourse and Dual Caps

Chapter 14 "Time Bars" (Articles 283–294, 12 articles) is modelled in `MaritimeTimeBar.lean` (44 theorems), covering all of Articles 283 to 294. Period arithmetic reuses `periodElapsed` from `MaritimeCore.lean`; one year is converted as 365 days and six months as 180 days, which is a modelling convention.

### Period type × accrual point (Articles 283–292)

Article 283 enumerates litigation and arbitration in `DisputeForum`; `disputeForumPermitted` permits both (`dispute_forum_permitted_both`). The other periods are carried by `TimeBar`, a pair of "claim category × accrual point"; the length is given by `timeBarYears`, the accrual point is enumerated in `AccrualPoint` and mapped by `timeBarOf`:

| Claim category | Period | Accrual point | Article |
|---|---|---|---|
| Carriage of goods by sea (against carrier / actual carrier) | 1 year | delivery or due delivery | 284(1) |
| Carriage of goods by sea (against shipper / consignee / transport document holder) | 1 year | knowledge or ought to have known of the infringement | 284(1) |
| Carriage of passengers by sea | 2 years | due disembarkation (death); disembarkation or due disembarkation (injury, luggage) | 285 |
| Ship charter | 2 years | knowledge or ought to have known of the infringement | 286 |
| Sea towage | 1 year | knowledge or ought to have known of the infringement | 287 |
| Ship collision | 2 years | occurrence of the collision | 288(1) |
| Collision recourse | 1 year | joint payment of damages | 288(2) |
| Salvage at sea | 2 years | termination of salvage operations | 289 |
| General average contribution | 1 year | conclusion of the general average adjustment | 290 |
| Marine insurance indemnity | 2 years | knowledge or ought to have known of the insured accident | 291 |
| Oil pollution damage from ships | 3 years | occurrence of the damage | 292 |

The ten periods are proved by `cargo_bar_one_year`, `passenger_bar_two_years`, `charter_bar_two_years`, `towage_bar_one_year`, `collision_bar_two_years`, `collision_recourse_bar_one_year`, `salvage_bar_two_years`, `general_average_bar_one_year`, `marine_insurance_bar_two_years`, and `oil_pollution_bar_three_years`. The two classes of counterparty in cargo carriage are distinguished by the Boolean parameter of `cargoClaimTimeBar` (`cargo_against_carrier_accrual`, `cargo_against_other_side_accrual`). `barredOn_iff_period_elapsed` proves that a claim is time-barred on a given day exactly when the start date plus the period is no later than that day.

### 90-day recourse time bar (Article 284(2))

`cargoRecourseTriggered` records the two triggering conditions: the period in the preceding paragraph has already expired, or less than ninety days remain before expiry. `cargoRecourseExpiry` fixes the expiry at "the day the recourse claimant settles the original compensation claim + 90 days". `cargo_recourse_triggered_of_expired` proves that expiry always triggers the recourse bar; `cargo_recourse_not_triggered_when_ample` proves no trigger where the period has not expired and at least ninety days remain; `recourse_extends_beyond_ordinary_expiry` proves that where less than ninety days remain, the recourse expiry falls after the ordinary expiry, so the recourse claimant receives the full ninety days; `ninety_days_shorter_than_cargo_year` proves that ninety days is shorter than the one-year cargo period (90 < 365).

### Dual caps (three years under Article 285, six years under Articles 290 and 292)

All three cases take `min ordinary expiry long-stop expiry`:

- **Passenger death (Article 285(1))**: `passengerDeathExpiry` distinguishes whether death occurred during carriage. Death during carriage runs two years from due disembarkation (`passenger_death_during_carriage`); death after disembarkation caused by an injury during carriage takes the earlier of two years from death and three years from disembarkation (`passenger_death_after_disembark_cap`, `passenger_death_cap_prevails`). Injury and luggage claims run two years from disembarkation or due disembarkation (`passenger_injury_baggage_from_disembark`).
- **General average contribution (Article 290)**: `generalAverageExpiry = min (adjustment end + 1 year) (voyage end + 6 years)`; `general_average_expiry_le_six_year_cap` proves the six-year cap, while `general_average_cap_prevails` and `general_average_ordinary_prevails` prove respectively that the cap prevails when the ordinary period runs past it and that the ordinary period prevails when it does not.
- **Oil pollution damage from ships (Article 292)**: `oilPollutionExpiry = min (damage occurrence + 3 years) (accident occurrence + 6 years)`; `oil_pollution_expiry_le_six_year_cap`, `oil_pollution_cap_prevails`, and `oil_pollution_ordinary_prevails` give the same two priority cases.

The long-stop is therefore not a separate period running on its own, but a ceiling on the ordinary period: whichever expires first governs.

### Suspension and interruption (Articles 293, 294)

- **Suspension (Article 293)**: `inFinalSixMonths` is true only within the last six months before expiry, namely `today < expiry` and `expiry ≤ today + 180` (the 180 days from 180 days before expiry through the day before expiry); `suspensionApplies` requires both that window and the existence of force majeure or another obstacle (`suspension_only_in_final_six_months`, `suspension_not_applied_before_final_six_months`, `suspension_only_before_expiry`, `suspension_not_applied_at_or_after_expiry`). The expiry day itself already counts as elapsed under `periodElapsed`, so `timeBarExpired` and `suspensionApplies` are mutually exclusive (`expired_and_suspended_disjoint`); the cargo one-year boundary regression `cargo_two_hundred_ninety_three_boundary_regression` fixes day 364 as not yet expired and open to suspension, day 365 as expired with no suspension, and day 366 as expired with no suspension. `suspendedExpiry` resets expiry to the day the cause is removed plus 180 days (`suspension_full_six_months_boundary`).
- **Interruption (Article 294)**: `InterruptionGround` enumerates the four general grounds — demand for performance, suit, arbitration, and the debtor's agreement to perform — plus the maritime-specific ground of applying for ship arrest (`interruption_ground_count`, `arrest_application_is_interruption_ground`). `interruptionStartDay` takes the application date for arrest (`arrest_interrupts_on_application_date`); `restartDay` takes the end of the relevant proceedings for suit, arbitration and arrest proceedings, and the interruption date otherwise (`suit_restarts_after_procedure_end`); `interruptionExpiry` adds the full period back from the restart date (`interruption_restart_gives_full_period`).
- **Differences from Articles 194 and 195 of the Civil Code**: the six-month consequence after the cause is removed matches the second paragraph of Article 194 of the Civil Code; however, this chapter states the suspension ground only as "force majeure or another obstacle" without listing the specific situations in Article 194. Interruption grounds are positively listed in four items, with no catch-all equivalent to Article 195's "other circumstances having the same effect as bringing a suit or applying for arbitration"; instead the second paragraph adds ship arrest as an interruption ground and fixes the interruption date at the application date. The comparison provisions are not registered as sources of this module. Article 28(2), registered in `MaritimeCore.lean`, provides that the one-year period for maritime liens may not be suspended or interrupted — a special exception to Chapter 14.

### Effect of expiry and interpretive gaps

Chapter 14 regulates only the period, its accrual, suspension and interruption. It does not provide whether the substantive claim is extinguished upon expiry, nor, as Article 192 of the Civil Code does, that expiry yields a defence. `timeBarExpired` records only the fact that the period has expired (`time_bar_expired_iff`); it does not equate expiry with extinction of the claim. The effect is registered as an interpretive gap to be filled by the general rules of the Civil Code and judicial interpretation.

Other modelling boundaries: periods are computed in days as `Nat`, without leap years or varying month lengths; "knowledge or ought to have known", "force majeure or another obstacle", "conclusion of the relevant proceedings", and "settling the original compensation claim" are facts for external determination, carried as `Bool` or date parameters; the cross-reference in Article 288(3) to claims under Article 179 is registered for coverage only, without unfolding the liability structure of Article 179. The three-year cap in Article 285 applies only to the branch of death after disembarkation caused by an injury during carriage.

### Statute and model registration

| Module | Statute ID | Edition | Articles registered | Theorems |
|---|---|---|---|---|
| `MaritimeTimeBar.lean` | `maritime_law` | 2025-10-28 | Articles 283–294 | 44 |

The primary source is Article 284 (the one-year cargo period and the 90-day recourse bar); the other eleven articles are registered in `statuteModel.supporting` as `relatedProvision`. `moduleJudgments` registers 24 substantive judgments (all 24 substantive `@[legal_model]` definitions are in the tuple), and the model value is that tuple, so source and judgments close over the same dependency closure. All 12 quotation blocks (`statuteText` and the per-article texts) are taken verbatim from `corpus/maritime_law.md`.

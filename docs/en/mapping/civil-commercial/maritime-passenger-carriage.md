## Maritime Law — contract of carriage of passengers by sea: carrier liability, passenger limits, and baggage rules

Module `CnLaw.Semantics.CivilCommercial.Maritime.MaritimePassengerCarriage`, namespace `CnLaw.Semantics.CivilCommercial.Maritime.MaritimePassengerCarriage`.

This batch lands `MaritimePassengerCarriage.lean`, covering Chapter V (Articles 105 to 126,
22 articles). The module has 49 theorems, reuses the period approach of `MaritimeCore`, and
compares `MaritimeCargoCarriage.exemptIn` to prove the difference between the two chapters'
exemption structures.

### Basis of liability: fault liability plus two presumptions, with no nautical-fault exemption

Article 112(1) requires fault on the part of the carrier or its servants or agents acting
within the scope of employment or entrustment. Paragraph 2 places the burden of proving
fault on the claimant, except in the cases of paragraphs 3 and 4. Paragraph 3 presumes fault
for personal injury, self-carried baggage, and baggage carried in the passenger's vehicle
when caused by sinking, collision, stranding, explosion, fire, or a defect of the ship
(`presumedFault` recognises only these six accident kinds for the first three heads;
`presumed_accident_categories_are_six` proves `presumedAccidents.length = 6`). Paragraph 4
presumes fault for all other baggage "whatever the accident" —
`other_luggage_presumed_regardless_of_cause` shows that other baggage is presumed even for a
cause outside the list. `burdenOnClaimant` proves the claimant bears the burden outside the
presumption (`claimant_bears_burden_outside_presumption`), and `establishesFault` proves that
within the presumption the carrier is deemed at fault without proof of fault and escapes only
by contrary evidence, while outside it fault must be proved
(`presumption_establishes_fault_and_rebuttal_clears`).

Unlike Article 52 in Chapter IV, Chapter V has no independent list of exemptions and **no
nautical-fault exemption**: fire is merely one of the accident kinds triggering the
presumption of fault, not an exemption. `passengerExemptions` lists passenger fault,
passenger intent, and passenger health; `no_nautical_fault_exemption_passenger_chapter`
compares `MaritimeCargoCarriage.exemptIn false ExemptCause.nauticalFault = true` and shows
that international carriage of goods has the nautical-fault exemption while the passenger
enumeration does not include it. Article 113 is modelled by `passengerFaultRelief` and
`exemptedByPassenger`: passenger intent excuses liability for both injury and baggage loss,
while health excuses only personal injury (`passenger_intent_or_health_excuse`).

### Passenger compensation limits (Article 115) and deductibles

Limits are recorded as integers in units of 0.01 of a unit of account (one hundredth of an SDR):

| Head | Statutory limit | Module constant (0.01 SDR) |
|---|---:|---:|
| Personal injury, per passenger | 175000 | 17500000 |
| Self-carried baggage, per passenger | 1800 | 180000 |
| Passenger vehicle (including baggage in it), per vehicle | 10000 | 1000000 |
| Other baggage, per passenger | 2700 | 270000 |

`passenger_limits_values` proves the four values; `passenger_limits_strictly_ordered` proves
self-carried < other baggage < vehicle < personal injury. Deductibles may be agreed only for
vehicles and other baggage, capped at 300 and 135 units of account respectively
(`deductible_caps_are_300_and_135`); `deductibleCap` is 0 for self-carried baggage and
personal injury (`self_carried_luggage_has_no_deductible`); exceeding the cap by one unit is
not allowed (`deductible_above_cap_invalid_below_valid`); `netOfDeductible` proves the
deduction never exceeds the loss (`deductible_never_increases_compensation`). A written
agreement may raise the limit, and `writtenHigherLimit` proves it can only raise, never lower,
the statutory limit (`written_agreement_never_lowers_limit`, echoing Article 108(2)).
`recoverWithinLimit` proves recovery is bounded by both the limit and the actual loss
(`recovery_within_limit`). Article 116 forfeiture depends on the party's own intent or
recklessness: `intent_or_recklessness_forfeits_limit` and
`each_party_forfeits_only_by_own_conduct` show that the carrier's limit is lost only through
the carrier's own conduct and the servant's limit only through the servant's own conduct.

### Contract, passenger duties, and baggage rules (Articles 105 to 114, 117)

- Article 105: `passengerContractOk` requires a suitable ship, carriage by sea, and payment
  of the fare (`passenger_contract_requires_all_three`).
- Article 106: `isPassenger` treats a person accompanying goods as a passenger only with the
  carrier's consent (`goods_escort_requires_carrier_consent`); `isLuggage` excludes live
  animals (`live_animals_excluded_from_luggage`).
- Article 107: `ticketVoucherRole` is registered as `.evidence`, not as a constitutive
  requirement (`ticket_voucher_is_evidence_not_constitutive`).
- Article 108: `voidClauseKinds.length = 4` (`void_clause_kinds_are_four`), and one void term
  does not affect the others (`void_clause_is_severable`).
- Article 109: `carriagePeriod` is "on board or (fare includes shuttle and shuttle leg and
  not in a port facility)"; `port_facility_time_excluded` and
  `shuttle_leg_requires_fare_inclusion` give the thresholds; port-facility time is included
  for self-carried baggage received and not yet returned
  (`self_carried_custody_extends_to_port`), and checked baggage's period starts at delivery
  (`checked_luggage_period_requires_delivery`).
- Articles 110 and 111: all four fare irregularities trigger supplementary payment
  (`any_fare_irregularity_triggers_supplement`); disembarkation requires refusal and does not
  extinguish the fare claim (`disembark_requires_refusal_and_claim_survives`); dangerous
  goods may be disposed of (`dangerous_goods_disposable`); disposal carries no liability for
  the carrier while the passenger answers for damage
  (`disposal_without_liability_and_passenger_bears_damage`).
- Article 114: `valuablesCap` proves zero without agreed custody, the statutory limit with
  custody, and the agreed higher amount where a written agreement raises it
  (`valuables_agreement_controls_cap`).
- Article 117: `inNoticeWindow` uses the inclusive window starting the day after the event and
  including the fifteenth day (`fifteenth_day_timely_and_sixteenth_late`); joint inspection
  waives written notice (`joint_inspection_waives_written_notice`); missing timely notice
  with no contrary evidence deems the baggage intact, while contrary evidence rebuts the
  deeming (`late_notice_deems_intact_unless_contrary_evidence`).

### Responsible parties, joint liability, and insurance (Articles 118 to 126)

Article 118: against the carrier, `chapterDefenceApplies` does not vary with whether the
claimant is a party or whether the claim sounds in contract or tort
(`defence_ignores_claimant_and_basis`); servants and agents must act within the scope of
employment or entrustment (`servant_defence_follows_scope`). Article 119: delegation does not
reduce the carrier's responsibility for the whole carriage
(`delegation_does_not_reduce_carrier_liability`), and the carrier answers for the actual
carrier's fault (`carrier_answers_for_actual_carrier_fault`). Article 120: the Chapter's
liability rules bind the actual carrier and its servants and agents
(`chapter_binds_actual_carrier_and_servants`). Article 121: a special agreement binds the
actual carrier only with its written express consent, while it always binds the carrier
(`special_agreement_consent_split`). Article 122: joint liability requires both to be liable
and is symmetric (`joint_liability_requires_both_and_is_symmetric`). Article 123:
`aggregateCap` caps total claims (`aggregate_cap_bounds_total`). Article 124: mutual recourse
is preserved (`mutual_recourse_preserved`). Article 125: liability insurance or a financial
guarantee, either one (`insurance_or_guarantee_required`). Article 126: passengers have a
direct claim and the carrier's forfeiture does not strip the insurer's limit benefit
(`direct_claim_and_insurer_limit_survive`); the insurer may defend on intentional conduct and
may invoke defences other than bankruptcy or liquidation (`insurer_defences_bifurcation`).

### Interpretive gap

**The limit head for valuables deposited with the carrier is unspecified**: Article 114(2)
provides that valuables agreed to be kept by the carrier are compensated "in accordance with
Article 115", but Article 115 grades limits as "personal injury / self-carried baggage /
vehicle (including its baggage) / other baggage". Whether deposited valuables fall under
self-carried baggage (1800 units) or other baggage (2700 units) is not stated.
`deposited_valuables_limit_category_gap` proves the two classifications yield unequal
amounts; it is registered as an `interpretiveGap`, not a legislative defect.

### Relation to the Chapter XI limitation regime

This module does not involve Article 220. Article 115 is Chapter V's per-passenger or
per-vehicle compensation limit; Article 220 is Chapter XI's casualty limit computed as the
certificated passenger capacity times 175000 units of account. Their interaction, and the
known split in Article 221 over how to combine limits when one casualty produces both
passenger personal injury and injury to crew or third parties, belongs to Chapter XI and is
not registered here.

### Key theorem index

| Section | Theorems |
|---|---|
| Basis of liability: fault liability plus two presumptions, with no nautical-fault exemption | `presumed_accident_categories_are_six`, `other_luggage_presumed_regardless_of_cause`, `claimant_bears_burden_outside_presumption`, `presumption_establishes_fault_and_rebuttal_clears`, `no_nautical_fault_exemption_passenger_chapter`, `passenger_intent_or_health_excuse` |
| Passenger compensation limits (Article 115) and deductibles | `passenger_limits_values`, `passenger_limits_strictly_ordered`, `deductible_caps_are_300_and_135`, `self_carried_luggage_has_no_deductible`, `deductible_above_cap_invalid_below_valid`, `deductible_never_increases_compensation`, `written_agreement_never_lowers_limit`, `recovery_within_limit`, `intent_or_recklessness_forfeits_limit`, `each_party_forfeits_only_by_own_conduct` |
| Contract, passenger duties, and baggage rules (Articles 105 to 114, 117) | `passenger_contract_requires_all_three`, `goods_escort_requires_carrier_consent`, `live_animals_excluded_from_luggage`, `ticket_voucher_is_evidence_not_constitutive`, `void_clause_kinds_are_four`, `void_clause_is_severable`, `port_facility_time_excluded`, `shuttle_leg_requires_fare_inclusion`, `self_carried_custody_extends_to_port`, `checked_luggage_period_requires_delivery`, `any_fare_irregularity_triggers_supplement`, `disembark_requires_refusal_and_claim_survives`, `dangerous_goods_disposable`, `disposal_without_liability_and_passenger_bears_damage`, `valuables_agreement_controls_cap`, `fifteenth_day_timely_and_sixteenth_late`, `joint_inspection_waives_written_notice`, `late_notice_deems_intact_unless_contrary_evidence` |
| Responsible parties, joint liability, and insurance (Articles 118 to 126) | `defence_ignores_claimant_and_basis`, `servant_defence_follows_scope`, `delegation_does_not_reduce_carrier_liability`, `carrier_answers_for_actual_carrier_fault`, `chapter_binds_actual_carrier_and_servants`, `special_agreement_consent_split`, `joint_liability_requires_both_and_is_symmetric`, `aggregate_cap_bounds_total`, `mutual_recourse_preserved`, `insurance_or_guarantee_required`, `direct_claim_and_insurer_limit_survive`, `insurer_defences_bifurcation` |
| Interpretive gap | `deposited_valuables_limit_category_gap` |

### Sources and model registration

| Module | Source id | Edition | Articles modelled | Theorems |
|---|---|---|---|---:|
| `MaritimePassengerCarriage.lean` | `maritime_law` | 2025-10-28 | Articles 105 to 126 (22 articles) | 49 |

The primary source is Article 115 (`statuteText`); the other 21 articles are registered as
`supporting` (`statuteText105` to `statuteText114`, `statuteText116` to `statuteText126`,
verbatim from `corpus/maritime_law.md`). `moduleJudgments` registers 56 substantive
judgments, and the value of `statuteModel` is that tuple, closing sources and judgments in
the same dependency closure.

### Not modelled

Behavioural standards ("suitable", "reckless", "knowing that damage would probably result")
and findings on accident cause, degree of fault, scope of employment, written consent, and
contrary evidence remain external facts. Conversion of units of account into RMB is outside
this module and reuses `MaritimeCore.sdrToRmbFen`; ship property rights and maritime liens,
carriage of goods, and limitation of maritime claims belong to `MaritimeShipSecurity`,
`MaritimeCargoCarriage`, `MaritimeCargoDocuments`, and the Chapter XI module.

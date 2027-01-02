## Maritime Law — General Provisions, Conflict Rules and Supplementary Provisions: the Ship Definition, Flag and Conflict Rules

Module `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeBasic`, namespace `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeBasic`.

Chapter 1 "General Provisions" (Articles 1–6, 6 articles), Chapter 15 "Application of Law in Foreign-related Relations" (Articles 295–305, 11 articles) and Chapter 16 "Supplementary Provisions" (Articles 306–310, 5 articles) are modelled in `MaritimeBasic.lean` (34 theorems), covering 22 articles. The corpus' actual chapter boundaries are 295–305 for Chapter 15 and 306–310 for Chapter 16; the calculation-unit conversion in Article 306 is already modelled in `MaritimeCore.lean` and is imported rather than duplicated.

### General provisions: sea carriage and the ship (Articles 2, 3)

**Sea carriage (Article 2)**: `SeaCarriage` carries the object of carriage (`CarriageKind`: goods, passengers) and the route (`CarriageRoute`: sea only, direct sea-to-river, direct river-to-sea, inland only). `isSeaCarriage` is true on the three non-inland routes; `is_sea_carriage_iff` proves the test is equivalent to "the route is not inland only"; `goods_and_passenger_both_sea_carriage` and `direct_and_inland_routes` prove both objects and both direct directions count, while inland-only carriage does not.

**The ship (Article 3)**: `Ship` carries five facts — sea-going vessel, other mobile marine unit, military use, government service use, gross tonnage — plus a tackle flag. The `isShip` test is:

```
isShip s = (s.isSeaGoing || s.isOtherMobileMarineUnit) && !s.military && !s.governmentService && 20 < s.grossTonnage
```

- **Excluded**: ships used for military purposes and government-service ships (`military_government_and_inland_excluded`); small craft of 20 gross tonnage or less (`tonnage_threshold` proves both 19 and 20 tonnes are excluded, while 21 tonnes and above qualify, following the rule that "below/above includes the boundary": 20 tonnes itself is within "or less" and is a small craft). Small craft are identified by gross tonnage; no separate fact parameter is introduced. An inland ship (neither sea-going nor a mobile marine unit) is not a ship under this article either.
- **Other mobile marine units**: such as offshore drilling platforms, are ships too (`sea_going_and_mobile_units_are_ships`).
- **Tackle**: the presence of ship's tackle does not change the `isShip` result (`tackle_does_not_change_status`); tackle follows the ship and is not a separate criterion.
- `is_ship_iff` gives the full unfolding of the test. `Ship` and `isShip` are the authoritative definitions given in this module; the other Maritime Law business modules carry ship requirements as their own Bool facts and are not modified in this batch.

### Nationality, flag and operation between domestic ports (Articles 4, 5)

- **Registration and flag (Article 4)**: `FlagFacts` carries whether the ship has been registered under Chinese law to acquire Chinese nationality, whether it lawfully flies the Chinese flag, and whether it unlawfully flies the flag of another country, region or organisation. `mayFlyChineseFlag` takes registration as the only test ("may", not "shall"); `flagBreach` is the disjunction of "Chinese ship not lawfully flying the Chinese flag" and "unlawfully flying another flag". `registered_ship_has_flag_right` and `flag_breach_rule` prove registration confers the flag right; lawful Chinese flag is no breach; a Chinese ship not lawfully flying its flag or unlawfully flying another flag is in breach; a foreign ship lawfully flying its own flag is not caught by the paragraph.
- **Carriage and towage between domestic ports (Article 5)**: `CoastalTradeFacts` carries nationality (`ShipNationality`: Chinese/foreign), the statutory or administrative-regulation exception (`statuteException`) and approval by the State Council transport department (`transportMinistryApproval`). `mayOperateDomesticPortTrade`: a Chinese ship may operate; a foreign ship needs approval or a statutory exception. `coastal_trade_rule` proves Chinese ships may operate and unapproved foreign ships without exception may not; `foreign_ship_permitted_by_approval_or_exception` proves both the approval and exception routes.

### Legislative aims and supervisory authorities (Articles 1, 6)

- The five legislative aims of Article 1 are enumerated in `LegislativeAim` (carriage relations, ship relations, parties' rights, marine ecology, high-quality development of carriage and trade); `legislative_aims_recorded` proves the list has all five.
- The three supervisory authorities of Article 6 are enumerated in `SupervisoryAuthority` (State Council transport department, the relevant local people's government, its transport department); `supervisory_authorities_recorded` proves all three are listed.

### Application of law in foreign-related relations (Articles 295–305)

The conflict rules use the `LegalSystem` enumeration for the connecting points (flag state, forum, place of tort, place of adjustment, place of voyage termination, place of oil damage, state of registration, place of construction, place of lien, closest connection, new flag state, original state of registration), with a family of selection functions. Given a dispute type and the relevant facts, the selection function returns the applicable law:

| Article | Dispute | Connecting point / rule | Selection function | Theorem |
|---|---|---|---|---|
| 295 | Contract | Party choice (unless the law provides otherwise); absent choice, closest connection; international sea carriage of goods with loading or discharge port in China applies Chapter 4 | `partyChoiceRespected`, `contractDefaultLaw`, `chapterFourApplies` | `party_choice_and_closest_connection`, `domestic_port_international_carriage_applies_chapter_four` |
| 296 | Ownership of ship | Flag state; after a change of flag, the new flag state (except a change caused by bareboat charter); under construction: state of registration if registered, place of construction if not | `ownershipAfterFlagChange`, `constructionVesselLaw` | `ownership_flag_change_rule`, `construction_vessel_law_rule` |
| 297 | Ship mortgage | Flag state; mortgage created before or during bareboat charter: original state of registration; under construction: same as ownership | `shipMortgageLaw`, `constructionVesselLaw` | `ship_mortgage_rule`, `under_construction_mortgage_uses_same_rule` |
| 298 | Maritime lien | Law of the forum | `maritimeLienLaw` | `security_interest_conflict_rules` |
| 299 | Possessory lien | Law of the place where the ship is retained | `possessoryLienLaw` | `security_interest_conflict_rules` |
| 300 | Mutual priority of maritime lien, possessory lien and mortgage | Law of the forum | `lienPriorityLaw` | `security_interest_conflict_rules` |
| 301 | Collision liability | Party agreement first; absent agreement, same-nationality ships: flag state; collision on the high seas: forum; otherwise: place of tort | `collisionLaw` | `collision_law_rule`, `collision_agreement_always_wins` |
| 302 | General average | Adjustment: place of adjustment; contribution claims: party agreement or place of voyage termination | `generalAverageAdjustmentLaw`, `generalAverageContributionLaw` | `general_average_conflict_rules` |
| 303 | Limitation of liability | Law of the forum | `liabilityLimitationLaw` | `limitation_and_oil_pollution_conflict_rules` |
| 304 | Oil pollution damage | Law of the place where the oil pollution damage results occur | `oilPollutionLaw` | `limitation_and_oil_pollution_conflict_rules` |
| 305 | Application of foreign law | Must not harm the public interest of the PRC (public order reservation) | `foreignLawMayApply` | `foreign_law_public_interest_bar` |

`collision_agreement_always_wins` proves party agreement prevails in every case (unaffected by same nationality, high seas or the place of tort). Where the same-nationality and high-seas connecting points overlap under Article 301, the special rule prevails: same-nationality ships colliding on the high seas are governed by the law of the flag state (one of the cases in `collision_law_rule`).

### Supplementary provisions (Articles 306–310)

- **Article 306 (calculation unit)**: `sdrBaseDays` records the three conversion dates (date of the court judgment, date of the arbitral award, date agreed by the parties), reusing `MaritimeCore.ConversionDate`. `sdr_definition_reuses_core` reuses `MaritimeCore.calc_unit_is_sdr` and `MaritimeCore.sdr_add` (conversion is additive in the number of units). The conversion function `sdrToRmbFen`, the rate structure `SdrRate` and `ConversionDate` all live in `MaritimeCore` and are not redefined here.
- **Article 307 (treaties and customs)**: `treatyPrecedence` is true iff China is a party, the treaty differs from this Law and the clause is not reserved; `treaty_precedence_rule` proves the three inapplicable cases. `customMayApply` requires that neither statute nor treaty provides and that the public interest is not harmed; `custom_law_rule` proves three cases.
- **Article 308 (international cooperation and reciprocity)**: `stateSupportsInternationalMaritimeCooperation` records state support for international maritime cooperation; `reciprocalMeasuresPermitted` is conditional on discriminatory measures; `international_cooperation_and_reciprocity` proves both cases.
- **Article 309 (mutual protection organisations)**: `MutualMember` enumerates shipowners, operators, managers and charterers; `MutualCoverKind` enumerates loss, liability and expense; `mutual_protection_organization_rule` proves all four member classes and all three covered kinds.
- **Article 310 (commencement)**: `maritimeLawCommencement` is 1 May 2026, proved by `maritime_law_commencement`.

### Modelling boundaries and interpretive gaps

- "Mobile marine unit", "used for military or government service", "discriminatory", "actual circumstances" and the like are matters of fact or defined elsewhere; they are carried by Bool parameters without unfolding the determination.
- **Interpretive positions**: Article 295's "unless the law provides otherwise" is represented by `statuteSpecialRule`; what law then applies is decided by that special provision and not presumed here. Article 296's exception for a flag change caused by bareboat charter is read as keeping the original flag state's law. Article 301's overlap of same nationality and high seas follows the special rule.
- **Interpretive gaps**: Chapter 15 does not provide for the case where foreign law cannot be ascertained (whether forum law substitutes), nor for renvoi, nor for mandatory rules beyond the public order reservation; this module does not create such rules.
- The Article 306 SDR conversion and the period algebra are reused from `MaritimeCore` and not rebuilt.

### Statute and model registration

| Module | Statute ID | Edition | Articles registered | Theorems |
|---|---|---|---|---|
| `MaritimeBasic.lean` | `maritime_law` | 2025-10-28 | Articles 1–6, 295–310 | 34 |

Source registration: the module registers `statuteText` (Article 1, the primary source) and `statuteText2`–`statuteText6`, `statuteText295`–`statuteText310` — 22 `@[legal_source]` entries, quotations taken verbatim from `corpus/maritime_law.md`.

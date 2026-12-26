## Maritime Law Chapter 3 — Crew: the Master's Powers, Abandonment Order and Agency Rules

Module `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCrew`, namespace `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCrew`.

Chapter 3 "Crew" (Articles 33–42, 10 articles) is modelled in `MaritimeCrew.lean` (25 theorems), covering all of Articles 33 to 42; Section 1 general provisions (33–36) and Section 2 the master (37–42).

### Scope of crew (Article 33)

Article 33 — "Crew means all persons serving on board, including the master" — is carried by the `Crew` structure with three facts: on board, serving on board, and the master-role flag. `isCrew` tests "on board and serving on board" (`is_crew_iff`); `crew_includes_master_and_excludes_non_serving` proves both that the master counts as crew and that a person on board who is not serving (e.g. a passenger) does not. Whether a person is "serving on board" is an external fact.

### Certificate requirements and delegation (Articles 34, 35)

| Article | Person and condition | Requirement |
|---|---|---|
| 34(1) | Chinese crew | Obtain a crew competency certificate and a health certificate under the laws and administrative regulations on crew management |
| 34(2) | Foreign crew working on a Chinese-flagged ship | Governed by the laws and administrative regulations on crew management |
| 35 | Chinese crew on ships engaged in international voyages | Hold the seafarer's book and relevant certificates issued by the maritime administration authority |

`certificateRequired` requires both the competency certificate and the health certificate of Chinese crew (`chinese_crew_certificate_requirement`); the paragraph does not directly cover foreign crew (`foreign_crew_certificate_outside_paragraph_one`, which does not mean foreign crew have no certificate requirements — paragraph 2 refers separately). `foreignCrewOnChineseShip` identifies "foreign nationality × Chinese-flagged ship" (`foreign_crew_on_chinese_ship_covered`); `seafarerBookRequired` requires both "Chinese nationality × international voyage" (`chinese_international_voyage_seafarer_book`).

**Delegation placeholders**: the specific certificate types, conditions of acquisition, issuance and inspection are left to the laws and administrative regulations on crew management; `certificateStandardsDelegated` records only this authorising interface (`certificate_standards_delegated`), without unfolding the subordinate legislation.

### Employment contract and referral (Article 36)

`crewEmploymentContractRequired` records the duty of the crew employer to conclude a labour contract with the crew under the relevant laws, administrative regulations and international treaties on crew labour and social security to which China is a party; `crewGapDelegated` records that matters of crew engagement and labour/social-security rights and duties not provided for in this Law are governed by the relevant laws and administrative regulations. Both are proved by `labor_contract_and_delegation`.

### The master's powers (Articles 37–39)

- **Management, command, orders and protection (Article 37)**: `orderBinds` takes "within the scope of authority" as a necessary condition and imposes a duty of compliance on crew, passengers and other persons on board (`order_within_scope_binds_onboard`); orders outside that scope fall outside the duty of compliance in this paragraph (`order_outside_scope_not_binding`). `ProtectedObject` enumerates seven protected objects — the ship, persons on board, documents, mail, cargo, other property and the ecological environment — and `masterProtectionDuty` is true for all seven (`master_protects_all_objects`).
- **Confinement and report (Article 38)**: `masterMayConfine` is conditional on a person being suspected of unlawful or criminal activity on board (`master_confine_power`); after taking measures the master shall make a report signed by the master and at least two persons on board. `twoSignersSufficient` sets the threshold as `n ≥ 2` (`two_signers_sufficient`, shared with the two witnesses in Article 39).
- **Birth, death and wills (Article 39)**: `vitalEventLoggingRequired` covers both birth and death; `deathCertificateInventoryRequired` requires an inventory of the deceased's belongings only for a death certificate (`vital_records_and_inventory`); `willAttestationRequired` records the duty to attest a will (`will_attested`). The article separately requires two witnesses to the certificate, sharing the signatory threshold with Article 38.

### Rescue and abandonment order (Article 40)

The rescue duty and the power to abandon ship in Article 40(1) are each conditional on an external fact: `masterOrganizesRescue` corresponds to "endangering the safety of persons on board and property" (`rescue_duty_when_endangered`); `masterMayAbandon` corresponds to "sinking or destruction is inevitable" (`abandon_only_when_inevitable`).

The abandonment order in Article 40(2) is modelled with `EvacueeClass` (passengers, crew, master) and `abandonRank` (0, 1, 2); `leavesBefore` means the smaller rank leaves first:

- **A total order at class level**: `evacuation_strict_stages` proves passengers before crew, crew before the master, passengers before the master; `evacuation_order_total` proves that of any two classes either they are the same class or one precedes the other.
- **A partial order at individual level (ties within a class)**: `master_last_and_same_class_tie` proves the master precedes no class (the master leaves last) and that no precedence arises within a class (no order among passengers or among crew; they may leave together).

It is therefore not a total order over every individual, but a layered structure of "a strict total order among the three classes × no order within a class". The master's leaving last is absolute and is not altered by acting appointment or by a pilot being on board. Pre-departure rescue and pollution-prevention measures are modelled with `PreDepartureItem`, enumerating the eight expressly listed objects (logbook, engine log, oil record book, radio log book, charts and documents used on the voyage, valuables, mail and cash, and closing oil tank valves and similar equipment); `preDepartureMeasureDue` is true for all eight (`pre_departure_measures_due`). The words "equipment and the like" are illustrative, and objects outside the enumeration are not judged.

### Pilot and the master's responsibility (Article 41)

`masterCommandResponsibilityDischargedByPilot` is false whether or not a pilot is on board: a pilot's conduct of navigation does not discharge the master's responsibility for managing and commanding the ship (`pilot_does_not_discharge_command`). The article only provides that the responsibility is not discharged; it does not determine whether the pilot himself bears liability.

### Boundaries of the agency rule and interpretive gaps (Article 42)

Article 42 provides only that where the master dies or is for some reason unable to perform his duties during a voyage, **the deck officer with the highest rank acts as master** (statutory acting appointment); `mayActAsMaster` requires all three of vacancy, deck-officer status and highest rank (`highest_deck_officer_may_act`), and the shipowner, operator or manager shall appoint a new master before the next port of departure (`newMasterRequiredBeforeNextDeparture`, `new_master_before_next_departure`).

**Boundary**: Chapter 3 does **not** provide for the master's general authority to enter into commercial contracts on behalf of the shipowner, for entrusted agency, apparent agency, or the effect of an act beyond authority. The master's special authority to conclude salvage contracts on behalf of the shipowner is in Article 184 and belongs to `MaritimeSalvage.lean`, outside this module's source registration; this chapter creates no general commercial agency and does not regulate the effect of an ultra vires act. The module registers both as interpretive gaps and does not read the acting appointment in Article 42 as a general rule of external agency.

### Modelling boundaries

"Suspected of unlawful or criminal activity", "other necessary measures", "scope of authority", "the relevant quarters", "family members", "sinking or destruction is inevitable" and "endangering the safety of persons on board and property" are matters of fact or to be defined by other norms; they are carried by `Bool` parameters or enumerations, without unfolding the determination process. "Other persons on board" in Article 37(2) and Article 40(1) is carried by `OnboardRole.otherOnboard`, without deciding whether they are "serving persons" under Article 33. Special rules on the master's powers in the chapters on carriage of goods, salvage, collision and general average are not repeated here. Matters delegated to subordinate legislation, such as certificate standards and crew labour and social security, are represented only as interfaces.

### Key theorem index

| Section | Theorems |
|---|---|
| Scope of crew (Article 33) | `is_crew_iff`, `crew_includes_master_and_excludes_non_serving` |
| Certificate requirements and delegation (Articles 34, 35) | `chinese_crew_certificate_requirement`, `foreign_crew_certificate_outside_paragraph_one`, `foreign_crew_on_chinese_ship_covered`, `chinese_international_voyage_seafarer_book`, `certificate_standards_delegated` |
| Employment contract and referral (Article 36) | `labor_contract_and_delegation` |
| The master's powers (Articles 37–39) | `order_within_scope_binds_onboard`, `order_outside_scope_not_binding`, `master_protects_all_objects`, `master_confine_power`, `two_signers_sufficient`, `vital_records_and_inventory`, `will_attested` |
| Rescue and abandonment order (Article 40) | `rescue_duty_when_endangered`, `abandon_only_when_inevitable`, `evacuation_strict_stages`, `evacuation_order_total`, `master_last_and_same_class_tie`, `pre_departure_measures_due` |
| Pilot and the master's responsibility (Article 41) | `pilot_does_not_discharge_command` |
| Boundaries of the agency rule and interpretive gaps (Article 42) | `highest_deck_officer_may_act`, `new_master_before_next_departure` |

### Statute and model registration

| Module | Statute ID | Edition | Articles registered | Theorems |
|---|---|---|---|---|
| `MaritimeCrew.lean` | `maritime_law` | 2025-10-28 | Articles 33–42 | 25 |

The primary source is Article 33 (definition of crew); the other nine are registered in `statuteModel.supporting` as `relatedProvision`. `moduleJudgments` registers 24 substantive judgments (all 24 substantive `@[legal_model]` definitions are in the tuple), and the model value is that tuple, so source and judgments close over the same dependency closure. `statuteText` and `statuteText34` to `statuteText42` — 10 quotation blocks — are taken verbatim from `corpus/maritime_law.md`. The types `Crew`, `CrewNationality`, `CertificateKind`, `OnboardRole`, `ProtectedObject`, `EvacueeClass` and `PreDepartureItem` are marked `legal_auxiliary`.

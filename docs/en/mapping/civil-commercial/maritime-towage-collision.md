## Maritime Law Chapters VII and VIII: towage contracts, the four collision cases, and the property/personal-injury dichotomy

Module `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeTowageAndCollision`, namespace `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeTowageAndCollision`.

Chapter VII (Articles 164–173, 10 articles) and Chapter VIII (Articles 174–179, 6 articles) total 16 articles. This batch lands `MaritimeTowageAndCollision.lean` (117 theorems), covering all 16 articles of both chapters.

### Formation, duties and termination of a towage contract

Article 164 breaks a maritime towage contract into four elements: the tower uses a tug, the towage is by sea, from one place to another, and the towed party pays the towage fee. `towageContractOk` conjoins four Boolean terms; `towage_contract_all_elements` gives the right combination and four counterexample theorems show that removing any single element defeats formation. The exclusion of harbour tug services in the second paragraph is captured by `harborTugCovered` (`harbour_tug_service_excluded`). Article 165's writing requirement is checked by `towageWrittenOk` (`oral_towage_fails`, `written_towage_ok`); its seven agreed terms are enumerated by `towageTerms`, of length exactly 7 (`towage_terms_count`).

Article 166 imposes **two-sided** tow-worthiness duties: seven facts for the tower (due care, seaworthiness, tow-worthiness, manning, towage tackle, supplies, other equipment) and five for the towed party (preparation, due care, tow-worthiness, truthful disclosure, towage certificates and related documents), each a conjunction. `tug_duties_all_required` and `towed_duties_all_required` turn the enumerated items into "all required", while `tug_missing_care_fails`, `towed_missing_certificates_fails` and similar theorems give single-miss counterexamples. `towageDutiesBothOk` records that the two parties' duties stand together.

Articles 167 and 168 split by the moment towage begins: where force majeure or another cause not attributable to either party prevents performance or continued performance, either party may terminate and neither is liable (`terminationAllowed`, `terminationMutualExemption`). Fee already paid before towage begins is refunded in full (`prestart_refund_full`); after towage begins the fee is fixed by the part actually completed (`earnedFee`: `earned_fee_zero_completed`, `earned_fee_full_completed`). `termination_fee_differs_by_phase` proves the same figures give different amounts in the two phases. Article 169's deemed performance requires both that the towed object cannot reach the destination and that it is handed over at a place near the destination or at a safe port or anchorage chosen by the tug's master, to the towed party or its agent (`alternativeDelivery`). Article 170's lien is expressed by `towageLienExists`, its object pinned to the towed object by `towageLienObjectIsTowed`.

### Article 171: internal fault liability, two exemptions, and suppletiveness

- **Fault proportions**: `proportionalShare loss own other = loss * own / (own + other)`. Where only one party is at fault it bears the whole loss (`single_fault_bears_full_loss`); where both are at fault the loss is split by the degrees of fault, and the shares conserve the loss subject to an explicit divisibility condition (`both_fault_shares_conserved`, `both_fault_pair_conserves`). Concrete figures are given by `share_30_of_100` and `share_70_of_100`, and a share never exceeds the loss (`share_capped_by_loss`).
- **Two exemptions**: `TugExemptGround` (nautical fault, salvage fault) applies only if the tower proves it (`tug_exemption_requires_proof`, `nautical_fault_exempts_tug_when_proved`, `salvage_fault_exempts_tug_when_proved`). The exemption reaches only the towed party's loss, not the tower's own (`exemption_only_against_towed_party_claim`).
- **Suppletiveness**: paragraph 3 ("applies only where the contract has no agreement or no different agreement") is split by `towageRuleEffective` into a statutory conclusion and an "agreed otherwise" bit (`towage_rules_default_only`, `towage_rules_apply_without_agreement`).

### Article 172: joint liability of the tower and towed party to third parties

Unlike the collision rules of Chapter VIII, towage makes the tower and the towed party **jointly** liable to third parties for both property loss and personal injury: `towageThirdPartyLiability` returns the full amount for both harm kinds (`towage_joint_liability_property`, `towage_joint_liability_injury`). Internal contribution is `towageContributionRight`; `towage_contribution_conservation` proves that after paying in full the payer recovers the other party's share, and `towage_contribution_30_70` gives the 30:70 arithmetic. The statutory contribution right yields only to a different agreement (`towageContributionDefault`). This module reads the first sentence's external joint liability as not variable by contract (`towageExternalJointAlways`, `towage_external_joint_not_derogable_by_contract`), confining the "unless otherwise agreed" clause to the second sentence's contribution right.

### Article 173: the characterisation switch (`requalifyAsCarriage`)

Article 173 is not a supplement to towage but a **switch of regime**: when three elements are all present, the whole tow is deemed carriage of goods by sea. `requalifyAsCarriage ownerTowsOwnOrOperatedBarge carriesCargo seaFromPortToPort` conjoins:

1. the tug owner tows a barge that it owns or operates (not another's barge);
2. the barge carries cargo;
3. the towage goes by sea from one port to another.

`all_three_conditions_requalify` gives the positive case; `no_cargo_stays_towage`, `unrelated_barge_stays_towage` and `same_port_not_requalified` give one counterexample per element. `regimeOfTowage` maps the result to the two-valued choice "maritime towage (Chapter VII)" or "carriage of goods by sea (Chapter IV)" (`requalified_is_carriage`, `nonrequalified_is_towage`).

### Chapter VIII: the four-way division of collision liability

`collisionOwnShare` compresses Articles 176, 177 and 178(1) into a six-branch function:

| Case | Provision | Outcome | Theorem |
|---|---|---|---|
| Force majeure or other cause not attributable to either party | 176 | no liability (0) | `no_fault_no_liability` |
| Cause that cannot be ascertained | 176 | no liability (0) | `unknown_cause_no_liability` |
| Fault of one ship | 177 | that ship bears all | `one_ship_fault_fully_liable` |
| Mutual fault | 178(1) first limb | split by degrees of fault | `both_faults_proportional_30_70`, `both_faults_proportional_70_30` |
| Equal degrees of fault | 178(1) second limb | equal split (loss/2) | `equal_faults_average` |
| Mutual fault, proportion unascertainable | 178(1) second limb | equal split (loss/2) | `ratio_unknown_average` |

**The key distinction**: "cause unascertainable" (176) and "mutual fault but proportion unascertainable" (178) are not the same. In the first even fault is undetermined and the outcome is zero; in the second both ships' fault is established and only the ratio is unknown, so the outcome is an equal split. `unknown_cause_vs_ratio_unknown` proves the amounts differ (0 versus 50 on a loss of 100); `unknown_cause_equals_no_fault_outcome` shows "cause unknown" and "no fault" match in amount while differing in premise; `equal_fault_and_unknown_ratio_same_outcome` shows "equal degrees" and "proportion unascertainable" match. Normalisation of the proportions is built into the denominator `own + other`; the shares sum exactly to the loss only when divisible, and `both_fault_pair_conserves` states the divisibility premise explicitly.

Article 174's four elements (contact, damage, sea or navigable waters connected to the sea, a ship) are `collisionOccurrenceOk`, with a counterexample for each missing element (`contact_required_for_collision`, etc.); paragraph 2 extends the chapter to non-military, non-government craft (`nonMilitaryCraftCovered`). Article 175 conditions the rescue duty on not seriously endangering the ship or its people (`collisionRescueDuty`) and lists four notice items — ship's name, home port, port of departure, port of destination — (`collisionNoticeItems` of length 4), limited to "as far as possible" (`collisionNoticeDuty`). Article 179 extends the chapter to improper manoeuvring or breach of navigation rules where no contact occurs but loss results (`noContactExtension`, with one positive and two counterexample theorems).

### Article 178: property loss (several) versus personal injury (joint and several) towards third parties

`HarmKind` (property loss, personal injury) is the harm kind. Article 178(2) first sentence addresses loss to the colliding ships and their cargo and other property on board, split by the paragraph-1 ratio (`bothShipsPropertyLiability`, `ship_and_cargo_loss_follows_fault_ratio`). As to third parties the rule forks:

- **Third-party property loss**: `collisionThirdPartyLiability .propertyLoss loss ownShare = ownShare`; each ship pays only its own share; `property_liability_capped` shows any payment up to that share is within the cap; `collisionContribution .propertyLoss = 0`, so several liability carries no internal contribution (`property_no_contribution`).
- **Third-party personal injury**: `collisionThirdPartyLiability .personalInjury loss ownShare = loss`; each party is liable externally for the full amount (joint and several). After full payment the payer deducts its own share and recovers the rest (`collisionContribution .personalInjury`, `injury_contribution_after_full_payment`); `full_payer_net_burden_is_own_share` proves conservation: after recovering the other ship's share the full payer's net burden is exactly its own share.
- **The core of the dichotomy**: `liability_dichotomy` proves, for `ownShare < loss`, that `property liability = ownShare < loss = personal-injury liability` — on the same collision and the same ratio the external liabilities strictly differ.

Cross-chapter comparison: `thirdPartyPropertyLiability` places Chapter VII towage's "joint (full)" beside Chapter VIII collision's "several (own share)", and `chapter_seven_and_chapter_eight_property_differ` proves they differ whenever the share is below the full amount.

### Intersection with ship security interests

Collision damages claims enter the maritime lien. `collisionSecurityOrder` reuses `MaritimeShipSecurity.securityPrecedes` directly; `collision_does_not_change_security_order` proves the proportional liability does not change the ranking of the four security kinds, with a concrete pair in `collision_maritime_lien_precedes_ship_lien`.

### Interpretive gaps found (all registered as `interpretiveGap`, not legislative defects)

1. **Rounding of the equal split (Article 178(1), last limb)**: for an odd loss the floor and ceiling readings diverge (`average_rounding_readings_diverge`), and the floor reading fails to conserve the loss (`average_floor_does_not_conserve`). The text fixes no rounding rule.
2. **The boundary between "cause unascertainable" and "proportion unascertainable"**: where one ship's fault is established but whether the other was also at fault cannot be established, the 176 zero-liability reading and the 178 equal-split reading give opposite outcomes (`unclear_mutual_fault_classification_changes_outcome`).
3. **Scope of the Article 173 requalification**: whether "deemed carriage of goods by sea" turns the whole contract into carriage or only the barge's cargo leg is unstated; the two readings differ numerically in `requalificationScope` (`requalification_scope_readings_differ`).
4. **Reach of "unless otherwise agreed" in Article 172**: it sits next to the contribution right, and whether a towage contract may weaken the first sentence's external joint liability to third parties (privity being in issue) is unstated. This module adopts the reading that the external joint liability stands and only the internal contribution is variable, leaving the other reading open.

### Sources and model registration

| Module | Law identity | Edition | Registered provisions | Theorems |
|---|---|---|---|---|
| `MaritimeTowageAndCollision.lean` | `maritime_law` | 2025-10-28 | Articles 164–179 | 117 |

The primary source is Article 178 (proportional collision liability and the third-party dichotomy), with the other fifteen articles registered as `supporting`. `moduleJudgments` registers 46 substantive judgments and `statuteModel`'s model value is exactly that tuple, so sources and judgments close over one dependency closure.

### Not modeled

Harbour tug services excluded by Article 164(2); the carrier's substantive rights and duties after Article 173's requalification, left to `MaritimeCargoCarriage` and `MaritimeCargoDocuments`; the internal ordering of maritime-lien claims under Articles 22 and 23, handled by `MaritimeShipSecurity`; and the behavioural standards and factual determinations — due care, tow-worthiness, safe port, degrees of fault, proof.

## Assembly Law Art. 29: Referral to Criminal Liability

Article 29 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) refers five categories of conduct—criminal acts during an assembly etc., carrying weapons, controlled knives or explosives, holding without permission or deviating from permitted times/places/routes while ignoring a dissolution order and seriously disrupting social order, surrounding or attacking State organs preventing normal official or State activities, and occupying public places, intercepting traffic or blocking traffic seriously disrupting order—to criminal liability under the Criminal Law.

Module `CnLaw.Semantics.Constitutional.Assembly.CriminalLiabilityReferral`, namespace `CnLaw.Semantics.Constitutional.Assembly.CriminalLiabilityReferral`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 29(1) (criminal acts) | Holding assembly etc. with criminal act ∧ criminal liability pursued under Criminal Law → paragraph 1 holds. | `art29_holding_with_crime_iff`, `art29_holding_with_crime_negated_iff`, `art29_holding_with_crime_edges` |
| Art. 29(2) (carrying weapons etc.) | Carries weapon, controlled knife or explosive ∧ criminal liability pursued under Criminal Law → paragraph 2 holds. | `art29_carrying_weapons_iff`, `art29_carrying_weapons_negated_iff`, `art29_carrying_weapons_edges` |
| Art. 29(3) (no permission or deviation etc.) | No application or permission denied or deviates from permitted times, places or route ∧ refuses dissolution order ∧ seriously disrupts social order ∧ responsible persons prosecuted → paragraph 3 holds. | `art29_unauthorised_or_deviating_conduct_iff`, `art29_unauthorised_or_deviating_conduct_negated_iff`, `art29_unauthorised_or_deviating_conduct_edges` |
| Art. 29(4) (surrounding or attacking State organs) | Surrounds or attacks State organs ∧ prevents normal official or State activities ∧ responsible persons prosecuted → paragraph 4 holds. | `art29_surrounding_or_attacking_organs_iff`, `art29_surrounding_or_attacking_organs_negated_iff`, `art29_surrounding_or_attacking_organs_edges` |
| Art. 29(5) (occupying public places etc.) | Occupies public places, intercepts vehicles/pedestrians or blocks traffic ∧ seriously disrupts public place or traffic order ∧ responsible persons prosecuted → paragraph 5 holds. | `art29_occupying_places_or_blocking_traffic_iff`, `art29_occupying_places_or_blocking_traffic_negated_iff`, `art29_occupying_places_or_blocking_traffic_edges` |

**Not included.** Specific findings on criminal acts, carried items, unauthorised or deviating conduct, serious disruption, prevention of normal activities and liability are left to external facts or authoritative interpretation; specific offences and penalties are determined under the Criminal Law.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect. Together with PRs #5112–#5126 this covers all 15 previously unregistered articles, bringing coverage to 36/36.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.CriminalLiabilityReferral`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/CriminalLiabilityReferral.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第029条.md`; national coverage registration is in [`data/semantic_coverage/assembly-criminal-liability.json`](../../../../data/semantic_coverage/assembly-criminal-liability.json).

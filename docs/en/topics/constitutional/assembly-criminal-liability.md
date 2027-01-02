# Referral to criminal liability: Assembly Law Art. 29

[中文](../../../topics/constitutional/assembly-criminal-liability.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/CriminalLiabilityReferral.lean) · [Mapping shard](../../mapping/constitutional/assembly-criminal-liability.md)

Article 29 of the Law on Assemblies, Processions and Demonstrations refers five categories of conduct—criminal acts during assemblies, carrying weapons/controlled knives/explosives, holding without permission or deviating while ignoring a dissolution order and seriously disrupting social order, surrounding or attacking State organs, and occupying public places or blocking traffic seriously disrupting order—to criminal liability under the Criminal Law.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- The five paragraphs are modeled separately without duplication.
- Not included: specific findings on criminal acts and liability; specific offences and penalties are determined under the Criminal Law.

## Boundary checked by the model

- **Art. 29(1)**: holding activity with criminal act ∧ criminal liability pursued.
- **Art. 29(2)**: carries weapon, controlled knife or explosive ∧ criminal liability pursued.
- **Art. 29(3)**: no permission or deviation ∧ refuses dissolution order ∧ seriously disrupts social order ∧ liability pursued.
- **Art. 29(4)**: surrounds or attacks State organs ∧ prevents normal official or State activities ∧ liability pursued.
- **Art. 29(5)**: occupies public places, intercepts vehicles/pedestrians or blocks traffic ∧ seriously disrupts public or traffic order ∧ liability pursued.

## Examples and boundaries

- Holds when all conjunctive requirements in a paragraph hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Seriously disrupts social order"**: link with Criminal Law offences such as gathering a crowd to disturb social order.
2. **"Persons in charge and directly responsible persons"**: scope.
3. **Carrying controlled knives**: identification standard.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 29 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.CriminalLiabilityReferral`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/CriminalLiabilityReferral.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

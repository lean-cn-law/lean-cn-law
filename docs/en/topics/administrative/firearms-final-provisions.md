# Firearm definition, special management and commencement date (Arts. 46–50): Firearms Control Law thematic batch

[中文](../../../topics/administrative/firearms-final-provisions.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/FirearmsControl/FinalProvisions.lean) · [Mapping shard](../../mapping/administrative/firearms-final-provisions.md)

This thematic batch covers the firearm definition, recreational air rifle allocation and management measures, film/TV prop firearm measures, museum/memorial/exhibition hall firearm measures, scope of major components and ammunition, authority for firearm management certificates, and the 1996-10-01 commencement date, completing 50/50 articles coverage of this Law by open PRs.

## Source and scope

- PRC Firearms Control Law (`cn_04_030`, amended and effective 2015-04-24).
- Does not duplicate existing `FirearmsControl.*` modules or the first three batches; covers 5 articles with 7 models.
- Not included: with all articles covered by open PRs, historical application and authoritative interpretation remain for legal review.

## Boundary checked by the model

- **Art. 46**: three elements — propellant (gunpowder/compressed gas etc.), tubular device firing metal projectiles or other substances, and sufficiency to cause injury/death or loss of consciousness.
- **Art. 47(1)**: allocation of air rifles of caliber ≤ 4.5 mm for recreational activities (exact Nat tenths of mm ≤ 45, boundaries 44/45/46); specific measures formulated by the State Council public security department.
- **Art. 47(2)**: film/TV prop firearm measures formulated by the State Council public security department jointly with the radio/film/TV administrative department.
- **Art. 47(3)**: museum/memorial/exhibition hall firearm measures formulated by the State Council public security department jointly with relevant administrative departments.
- **Art. 48**: major components of firearms and ammunition used for firearms are subject to the relevant provisions of this Law.
- **Art. 49**: firearm management certificates are formulated by the State Council public security department.
- **Art. 50**: effective 1996-10-01; 1996-09-30 negated, 1996-10-01 established, invalid dates undetermined.

## Examples and boundaries

- Conjunctive models hold where all listed items hold; negated where any is negated; undetermined where any is undetermined.
- For Art. 47(1), calibers 44/45 tenths of a millimetre with other conditions satisfied may be equipped; at 46 tenths (4.6 mm) the authorization condition fails even if not equipped, while satisfying other conditions without allocation is negated.

## Questions for legal review

1. **Open-ended "etc." in Art. 46**: scope of propellants and projectiles.
2. **Caliber 4.5 mm and recreational activity boundary in Art. 47**: air rifle identification standards and specific measures.
3. **Film/TV and museum measures in Art. 47**: joint formulation authority and procedure.
4. **Major component/ammunition scope in Art. 48** and historical transition under Art. 50.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 46–50 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.FirearmsControl.FinalProvisions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All seven models provide dual iff characterisations (`.established` and `.negated`); the date model additionally characterises invalid dates as undetermined.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/FinalProvisions.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

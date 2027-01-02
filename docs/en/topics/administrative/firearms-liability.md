# Firearm criminal and detention liability (Arts. 39, 40, 41, 42, 45): Firearms Control Law thematic batch

[中文](../../../topics/administrative/firearms-liability.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/FirearmsControl/Liability.lean) · [Mapping shard](../../mapping/administrative/firearms-liability.md)

This thematic batch covers unlicensed manufacture/trade/transport of firearms, unit crime, designated manufacturers'/sellers' listed violations, illegal possession/concealment and illegal transport/carrying into or out of China, unsafe firearm transport and detention of not more than 15 days where no crime is constituted, and public security staff's listed misconduct liability.

## Source and scope

- PRC Firearms Control Law (`cn_04_030`, amended and effective 2015-04-24).
- Does not duplicate existing `FirearmsControl.*` modules or the first two batches; covers 5 articles with 8 models.
- Not included: Arts. 43–44 and 46–50 left for later batches.

## Boundary checked by the model

- **Art. 39(1)**: unlicensed manufacture, trade or transport of firearms leads to criminal liability under the Criminal Law.
- **Art. 39(2)**: where a unit commits the preceding paragraph's act, fine the unit and pursue criminal liability of directly responsible managers/personnel under the Criminal Law.
- **Art. 40**: designated manufacturers/sellers committing one of three listed acts are fined and their directly responsible personnel face criminal liability; the public security organ may order suspension or revoke licences.
- **Art. 41**: illegal possession/concealment of firearms, or illegal transport/carrying of firearms into or out of China, leads to criminal liability under the Criminal Law.
- **Art. 42**: serious violations of firearm transport safety rules lead to criminal liability under the Criminal Law; where no crime is constituted, the public security organ detains directly responsible persons for not more than 15 days (exact Nat 15, boundaries 14/15/16).
- **Art. 45**: public security staff committing one of four listed acts face criminal liability; where no crime is constituted, administrative sanction is given under the law.

## Examples and boundaries

- Conjunctive models hold where all listed items hold; negated where any is negated; undetermined where any is undetermined.
- The Art. 42 detention model holds at 15 days and is negated at 16 days where no crime is constituted; it also holds at 14 days.

## Questions for legal review

1. **Crime elements in Arts. 39, 40, 41, 45**: specific offences, prosecution thresholds and unit-crime findings.
2. **"Serious circumstances" and "no crime constituted" in Art. 42**: boundary between administrative detention and criminal liability.
3. **"May order suspension or revoke licences" in Art. 40**: discretion standards for the authorized measures.
4. **"Administrative sanction under the law" in Art. 45**: types and procedures.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 39, 40, 41, 42, 45 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.FirearmsControl.Liability`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All eight models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/Liability.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

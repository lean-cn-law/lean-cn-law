# Transiting or staying persons and third-State diplomatic couriers: Diplomatic Privileges Regulations Art. 22

[中文](../../../topics/constitutional/diplomatic-privileges-transiting-persons-couriers.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TransitingPersonsAndCouriers.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-transiting-persons-couriers.md)

Article 22 of the Regulations provides that three categories of persons transiting or staying in China enjoy necessary immunity and inviolability, and that third-State diplomatic couriers and bags transiting China are handled with reference to Arts. 10 and 11.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- The paragraphs are modeled separately; paragraph 1 quotation includes the full list.
- Not included: specific findings on the three categories, third-State couriers and reference to Arts. 10 and 11.

## Boundary checked by the model

- **Art. 22(1)**: one of transiting third-State diplomats and family, foreign officials with diplomatic visa/passport, or other foreign visitors approved by PRC Government.
- **Art. 22(2)**: third-State courier and bag transiting China ∧ handled with reference to Arts. 10 and 11.

## Examples and boundaries

- Paragraph 1 holds if any one of the three items holds; negated when all three are negated.
- Paragraph 2 holds when both requirements hold; negated when either is negated.

## Questions for legal review

1. **"Minor children"**: age standard.
2. **"Diplomatic visa or diplomatic passport"**: scope of visa-exemption States.
3. **"With reference to Arts. 10 and 11"**: boundary between reference and direct application.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 22 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TransitingPersonsAndCouriers`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TransitingPersonsAndCouriers.lean --check-downstream`: 16 candidates (16 valid, 0 invalid), 16/16 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

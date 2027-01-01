# Compulsory licence and export of medicines for public health purposes: Patent Law Art. 55

[中文](../../../topics/civil-commercial/patent-public-health-compulsory-license.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentPublicHealthCompulsoryLicense.lean) · [Mapping shard](../../mapping/civil-commercial/patent-public-health-compulsory-license.md)

Article 55 provides that for public health purposes, the State Council patent administration department may grant a compulsory licence to manufacture and export a patented medicine to countries or regions complying with relevant international treaties to which the PRC is a party.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `PatentCompulsoryLicense` and other modules.
- Not included: specific findings on public health purposes, patented medicines and treaty-compliant countries/regions.

## Boundary checked by the model

- **Art. 55**: where for public health purposes ∧ a patented medicine is involved, a compulsory licence may be granted to manufacture and export to treaty-compliant countries/regions.

## Examples and boundaries

- Unestablished preconditions are treated as not triggered and hold; established preconditions with licence granted holds; established preconditions without licence are negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Public health purposes"**: alignment with the TRIPS Agreement, Doha Declaration paragraph 6 mechanism and the Amendment Protocol.
2. **"Countries or regions complying with relevant international treaties to which the PRC is a party"**: determination and updating of the list.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 55 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicHealthCompulsoryLicense`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentPublicHealthCompulsoryLicense.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

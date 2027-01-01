# Cross compulsory licences for dependent patents: Patent Law Art. 56

[中文](../../../topics/civil-commercial/patent-dependent-compulsory-license.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentDependentCompulsoryLicense.lean) · [Mapping shard](../../mapping/civil-commercial/patent-dependent-compulsory-license.md)

Article 56 has two paragraphs covering compulsory licensing where a later patent represents major technological progress and depends on an earlier patent, and reciprocal licensing of the later patent once the former licence is granted.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `PatentCompulsoryLicense` and other modules.
- Not included: specific findings on significant economic major technological progress, implementation dependence, applications and licensing acts.

## Boundary checked by the model

- **Art. 56 para. 1**: later patent significant economic major technological progress ∧ implementation depends on earlier patent ∧ later patentee applies → may grant compulsory licence to implement earlier patent.
- **Art. 56 para. 2**: compulsory licence for earlier patent granted under preceding paragraph ∧ earlier patentee applies → may grant compulsory licence to implement later patent.

## Examples and boundaries

- Unestablished preconditions are treated as not triggered and hold; all preconditions with grant hold; all preconditions without grant are negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Major technological advance of significant economic significance"**: determining authority, criteria and relation to subsequent compulsory licensing conditions.
2. **"Depends on implementation of the earlier invention or utility model"**: factual dependence or legally necessary implementation.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 56 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDependentCompulsoryLicense`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentDependentCompulsoryLicense.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

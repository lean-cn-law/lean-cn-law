# Measures supporting representative transmitters: Intangible Cultural Heritage Law Art. 30

[中文](../../../topics/administrative/intangible-heritage-transmitter-support.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/TransmitterSupportMeasures.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-transmitter-support.md)

Article 30 of the Intangible Cultural Heritage Law provides that county-level and above culture departments, as needed, take one of four measures—venue, funding, support for public welfare activities or other measures—to support representative transmitters in inheritance and dissemination.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- Does not duplicate existing `IntangibleHeritage` modules.
- Not included: specific findings on culture departments, support as needed and the four measures.

## Boundary checked by the model

- **Art. 30**: county-level or above culture department ∧ supports representative transmitters as needed ∧ one of the four measures applies.

## Examples and boundaries

- Where the subject and support-as-needed requirements both hold: at least one of the four measures established → established; all four measures negated → negated; none of the four measures established and some measure undetermined → undetermined; subject or support requirement negated → negated.

## Questions for legal review

1. **"As needed"**: who judges and by what criteria.
2. **"Necessary" in items (1)–(2)**: venue and funding determination.
3. **Item (4) residual**: scope of other measures.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 30 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.TransmitterSupportMeasures`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/TransmitterSupportMeasures.lean --check-downstream`: 22 candidates (22 valid, 0 invalid), 22/22 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

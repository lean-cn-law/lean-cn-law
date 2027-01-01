# Implementation of open licences, annual fee reduction and licence-type restrictions: Patent Law Art. 51

[中文](../../../topics/civil-commercial/patent-open-license-implementation.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseImplementation.lean) · [Mapping shard](../../mapping/civil-commercial/patent-open-license-implementation.md)

Article 51 has three paragraphs covering notice and payment for open licence use, annual fee reduction, and ordinary licence negotiation with restrictions on exclusive/sole licences.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `PatentOpenLicense`, `PatentOpenLicenseDeclarations` and other modules.
- Not included: specific findings on willingness, written notice, fee payment, annual fee reduction and licence types.

## Boundary checked by the model

- **Art. 51 para. 1**: where a person is willing to implement an open-licensed patent, written notice ∧ payment per announced method/standard ∧ obtaining implementation licence.
- **Art. 51 para. 2**: during open licence implementation, annual fees paid by patentee are reduced accordingly.
- **Art. 51 para. 3**: negotiable ordinary licence ∧ no exclusive licence ∧ no sole licence.

## Examples and boundaries

- Paras. 1–2: unestablished condition is treated as not triggered and holds; established condition with consequence holds; established condition without consequence is negated; undetermined facts propagate under strong Kleene semantics.
- Para. 3: holds where all three hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Immediately obtains patent implementation licence" in para. 1**: whether patentee confirmation or registration is required.
2. **Annual fee reduction extent in para. 2**: whether period and ratio are set by departmental rules.
3. **"Ordinary licence" in para. 3**: whether filing is required under open licensing.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 51 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseImplementation.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

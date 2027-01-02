# Commencement and promulgation: Nationality Law Art. 18

[中文](../../../topics/constitutional/nationality-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityCommencement.lean) · [Mapping](../../mapping/constitutional/nationality-commencement.md)

Article 18 of the Nationality Law provides: 本法自公布之日起施行。

## Sources and scope

- The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10).
- Distinct from the existing `Nationality` modules; no duplication.
- Not covered: specific assessment of promulgation and commencement date.

## Boundaries proved by the model

- **Article 18**: this Law takes effect on the date of promulgation.

## Examples and boundaries

- Single element: established / negated / undetermined.

## Questions for legal review

1. **“Date of promulgation”**: mode of promulgation and date determination.
2. **Transitional coordination**: coordination with prior nationality rules.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 18 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityCommencement` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityCommencement.lean --check-downstream` generated 2 candidates (2 valid, 0 invalid), killed 2/2 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

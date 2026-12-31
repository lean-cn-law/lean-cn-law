# Commencement date: Foreign State Immunity Law Art. 23

[中文](../../../topics/constitutional/foreign-state-immunity-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Immunity/Commencement.lean) · [Mapping](../../mapping/constitutional/foreign-state-immunity-commencement.md)

Article 23 of the Foreign State Immunity Law provides: 本法自2024年1月1日起施行。

## Sources and scope

- The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01).
- Distinct from the existing `Immunity` modules; no duplication.
- Not covered: specific assessment of effect of the commencement date.

## Boundaries proved by the model

- **Article 23**: this Law takes effect on January 1, 2024.

## Examples and boundaries

- Single element: established / negated / undetermined.

## Questions for legal review

1. **Transitional coordination**: coordination with other laws and international treaties.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 23 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.Immunity.Commencement` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.Commencement.lean --check-downstream` generated 2 candidates (2 valid, 0 invalid), killed 2/2 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

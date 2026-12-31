# Commencement date: Sports Law Art. 122

[中文](../../../topics/administrative/sports-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/Commencement.lean) · [Mapping](../../mapping/administrative/sports-commencement.md)

Article 122 of the Sports Law provides: 本法自2023年1月1日起施行。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of effect of the commencement date.

## Boundaries proved by the model

- **Article 122**: this Law takes effect on January 1, 2023.

## Examples and boundaries

- Single element: established / negated / undetermined.

## Questions for legal review

1. **Transitional coordination**: coordination with other laws and norms.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 122 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.Commencement` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.Commencement.lean --check-downstream` generated 2 candidates (2 valid, 0 invalid), killed 2/2 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

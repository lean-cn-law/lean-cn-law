# Commencement date: Metrology Law Art. 34

[中文](../../../topics/economic/metrology-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Metrology/MetrologyCommencement.lean) · [Mapping](../../mapping/economic/metrology-commencement.md)

Article 34 of the Metrology Law provides: 本法自1986年7月1日起施行。

## Sources and scope

- The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26).
- Distinct from the existing `Metrology` modules; no duplication.
- Not covered: specific assessment of effect of the commencement date.

## Boundaries proved by the model

- **Article 34**: this Law takes effect on July 1, 1986.

## Examples and boundaries

- Single element: established / negated / undetermined.

## Questions for legal review

1. **Transitional coordination**: coordination with other laws and norms.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 34 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.Metrology.MetrologyCommencement` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.MetrologyCommencement.lean --check-downstream` generated 2 candidates (2 valid, 0 invalid), killed 2/2 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

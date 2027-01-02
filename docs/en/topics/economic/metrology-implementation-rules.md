# Formulation and approval of implementation rules: Metrology Law Art. 33

[中文](../../../topics/economic/metrology-implementation-rules.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Metrology/ImplementationRules.lean) · [Mapping](../../mapping/economic/metrology-implementation-rules.md)

Article 33 of the Metrology Law provides: 国务院计量行政部门根据本法制定实施细则，报国务院批准施行。

## Sources and scope

- The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26).
- Distinct from the existing `Metrology` modules; no duplication.
- Not covered: specific assessment of formulating body, formulation per Law and approval procedure.

## Boundaries proved by the model

- **Article 33**: State Council metrology administrative department ∧ formulates implementation rules in accordance with this Law ∧ submits to State Council for approval and implementation.

## Examples and boundaries

- Three-way conjunction: all necessary conditions established → established; any element explicitly negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Implementation rules”**: hierarchy of authority of the rules.
2. **“Submitted to State Council for approval”**: approval procedure and publication.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 33 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.Metrology.ImplementationRules` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.ImplementationRules.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

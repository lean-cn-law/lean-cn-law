# State Council metrology department establishes benchmark instruments: Metrology Law Art. 5

[中文](../../../topics/economic/metrology-benchmark-authority.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Metrology/BenchmarkInstrumentsAuthority.lean) · [Mapping](../../mapping/economic/metrology-benchmark-authority.md)

Article 5 of the Metrology Law provides: 国务院计量行政部门负责建立各种计量基准器具，作为统一全国量值的最高依据。

## Sources and scope

- The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26).
- Distinct from the existing `Metrology` modules; no duplication.
- Not covered: specific assessment of responsible department, establishment of benchmark instruments and supreme basis status.

## Boundaries proved by the model

- **Article 5**: State Council metrology administrative department ∧ establishes various metrology benchmark instruments ∧ serves as the supreme basis for unifying national measurement values.

## Examples and boundaries

- Three-way conjunction: all necessary conditions established → established; any element explicitly negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Supreme basis”**: traceability of benchmark instruments and international comparison.
2. **“Various metrology benchmark instruments”**: establishment procedure and approval.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 5 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.Metrology.BenchmarkInstrumentsAuthority` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.BenchmarkInstrumentsAuthority.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

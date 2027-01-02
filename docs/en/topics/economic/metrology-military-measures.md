# Supervision and management measures for military and defense science/industry metrology work: Metrology Law Art. 32

[中文](../../../topics/economic/metrology-military-measures.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Metrology/MilitaryAndDefenseMetrologyMeasures.lean) · [Mapping](../../mapping/economic/metrology-military-measures.md)

Article 32 of the Metrology Law provides: 中国人民解放军和国防科技工业系统计量工作的监督管理办法，由国务院、中央军事委员会依据本法另行制定。

## Sources and scope

- The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26).
- Distinct from the existing `Metrology` modules; no duplication.
- Not covered: specific assessment of military/defense metrology work and formulation of measures.

## Boundaries proved by the model

- **Article 32**: metrology work of the PLA and defense science, technology and industry system ∧ supervision and management measures separately formulated by the State Council and the Central Military Commission in accordance with this Law.

## Examples and boundaries

- Two-way conjunction: all necessary conditions established → established; any element explicitly negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Separately formulated”**: content and effective transition of the measures.
2. **“Defense science, technology and industry system”**: scope of application.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 32 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.Metrology.MilitaryAndDefenseMetrologyMeasures` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.MilitaryAndDefenseMetrologyMeasures.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

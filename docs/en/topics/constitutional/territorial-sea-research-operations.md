# Approval and handling of research and marine operations: Territorial Sea and Contiguous Zone Law Art. 11

[中文](../../../topics/constitutional/territorial-sea-research-operations.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/TerritorialSea/ResearchAndMarineOperations.lean) · [Mapping](../../mapping/constitutional/territorial-sea-research-operations.md)

Article 11 of the Territorial Sea and Contiguous Zone Law provides: 任何国际组织、外国的组织或者个人，在中华人民共和国领海内进行科学研究、海洋作业等活动，须经中华人民共和国政府或者其有关主管部门批准，遵守中华人民共和国法律、法规。违反前款规定，非法进入中华人民共和国领海进行科学研究、海洋作业等活动的，由中华人民共和国有关机关依法处理。

## Sources and scope

- The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25).
- Distinct from the existing `TerritorialSea` modules; no duplication.
- Not covered: specific assessment of subjects, activities, approval, compliance and handling.

## Boundaries proved by the model

- **Article 11(1)**: international or foreign organization/individual ∧ conducts scientific research, marine operations etc. in PRC territorial sea ∧ approved ∧ complies with PRC laws and regulations.
- **Article 11(2)**: violates preceding paragraph ∧ illegally enters PRC territorial sea for such activities ∧ handled by PRC relevant authorities according to law.

## Examples and boundaries

- Two paragraphs modelled separately, each a conjunction.

## Questions for legal review

1. **“Scientific research, marine operations and other activities”**: scope of activities.
2. **“Handled according to law”**: handling measures and competent authorities.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 11 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ResearchAndMarineOperations` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.ResearchAndMarineOperations.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

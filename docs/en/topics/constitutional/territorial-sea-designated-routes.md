# Designated sea lanes and traffic separation schemes: Territorial Sea and Contiguous Zone Law Art. 9

[中文](../../../topics/constitutional/territorial-sea-designated-routes.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/TerritorialSea/DesignatedSeaRoutes.lean) · [Mapping](../../mapping/constitutional/territorial-sea-designated-routes.md)

Article 9 of the Territorial Sea and Contiguous Zone Law provides: 为维护航行安全和其他特殊需要，中华人民共和国政府可以要求通过中华人民共和国领海的外国船舶使用指定的航道或者依照规定的分道通航制航行，具体办法由中华人民共和国政府或者其有关主管部门公布。

## Sources and scope

- The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25).
- Distinct from the existing `TerritorialSea` modules; no duplication.
- Not covered: specific assessment of navigational safety, designated route requirements and publishing authority.

## Boundaries proved by the model

- **Article 9**: for navigational safety and other special needs ∧ may require foreign ships to use designated sea lanes or prescribed traffic separation schemes ∧ specific measures published by government or competent department.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Other special needs”**: scope of special needs.
2. **“Traffic separation scheme”**: content and alignment with international standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 9 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.DesignatedSeaRoutes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.DesignatedSeaRoutes.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

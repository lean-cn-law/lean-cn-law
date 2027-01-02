# Legislative purpose: Territorial Sea and Contiguous Zone Law Art. 1

[中文](../../../topics/constitutional/territorial-sea-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/TerritorialSea/TerritorialSeaPurpose.lean) · [Mapping](../../mapping/constitutional/territorial-sea-purpose.md)

Article 1 of the Territorial Sea and Contiguous Zone Law provides: 为行使中华人民共和国对领海的主权和对毗连区的管制权，维护国家安全和海洋权益，制定本法。

## Sources and scope

- The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25).
- Distinct from the existing `TerritorialSea` modules; no duplication.
- Not covered: specific assessment of sovereignty, control rights, national security and maritime rights/interests.

## Boundaries proved by the model

- **Article 1**: exercises sovereignty over territorial sea ∧ exercises control rights over contiguous zone ∧ safeguards national security and maritime rights and interests.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Maritime rights and interests”**: scope of rights and interests.
2. **“Control rights”**: specific matters of contiguous zone control rights.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 1 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaPurpose` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaPurpose.lean --check-downstream` generated 9 candidates (9 valid, 0 invalid), killed 9/9 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

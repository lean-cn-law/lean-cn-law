# Spatial extent of territorial sea sovereignty: Territorial Sea and Contiguous Zone Law Art. 5

[中文](../../../topics/constitutional/territorial-sea-sovereignty-extent.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/TerritorialSea/TerritorialSeaSovereigntyExtent.lean) · [Mapping](../../mapping/constitutional/territorial-sea-sovereignty-extent.md)

Article 5 of the Territorial Sea and Contiguous Zone Law provides: 中华人民共和国对领海的主权及于领海上空、领海的海床及底土。

## Sources and scope

- The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25).
- Distinct from the existing `TerritorialSea` modules; no duplication.
- Not covered: specific assessment of spatial extent of sovereignty.

## Boundaries proved by the model

- **Article 5**: sovereignty extends to the airspace above the territorial sea ∧ its seabed ∧ its subsoil.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Airspace above the territorial sea”**: vertical limits.
2. **“Seabed and subsoil”**: coordination with traditional law of the sea institutions.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 5 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaSovereigntyExtent` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaSovereigntyExtent.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

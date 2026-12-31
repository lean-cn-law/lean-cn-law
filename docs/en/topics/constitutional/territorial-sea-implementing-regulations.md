# Formulation of relevant regulations: Territorial Sea and Contiguous Zone Law Art. 16

[中文](../../../topics/constitutional/territorial-sea-implementing-regulations.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/TerritorialSea/ImplementingRegulations.lean) · [Mapping](../../mapping/constitutional/territorial-sea-implementing-regulations.md)

Article 16 of the Territorial Sea and Contiguous Zone Law provides: 中华人民共和国政府依据本法制定有关规定。

## Sources and scope

- The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25).
- Distinct from the existing `TerritorialSea` modules; no duplication.
- Not covered: specific assessment of formulating organ and legal basis.

## Boundaries proved by the model

- **Article 16**: the PRC Government formulates relevant regulations in accordance with this Law.

## Examples and boundaries

- Single element: established / negated / undetermined.

## Questions for legal review

1. **“Relevant regulations”**: form and effect of the regulations.
2. **“In accordance with this Law”**: scope of delegation.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 16 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ImplementingRegulations` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.ImplementingRegulations.lean --check-downstream` generated 2 candidates (2 valid, 0 invalid), killed 2/2 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

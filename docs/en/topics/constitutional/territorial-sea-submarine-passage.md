# Obligations of foreign submarines in passage: Territorial Sea and Contiguous Zone Law Art. 7

[中文](../../../topics/constitutional/territorial-sea-submarine-passage.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/TerritorialSea/SubmarinePassage.lean) · [Mapping](../../mapping/constitutional/territorial-sea-submarine-passage.md)

Article 7 of the Territorial Sea and Contiguous Zone Law provides: 外国潜水艇和其他潜水器通过中华人民共和国领海，必须在海面航行，并展示其旗帜。

## Sources and scope

- The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25).
- Distinct from the existing `TerritorialSea` modules; no duplication.
- Not covered: specific assessment of transit and performance of obligations.

## Boundaries proved by the model

- **Article 7**: foreign submarines and other submersibles transit PRC territorial sea ∧ navigate on the surface ∧ display their flags.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Show their flags”**: manner and standards of flag display.
2. **“Other submersibles”**: scope determination.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 7 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.SubmarinePassage` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.SubmarinePassage.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

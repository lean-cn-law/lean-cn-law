# Unified multi-ethnic state and nationality of all ethnic groups: Nationality Law Art. 2

[中文](../../../topics/constitutional/nationality-multiethnic-principle.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityMultiEthnicPrinciple.lean) · [Mapping](../../mapping/constitutional/nationality-multiethnic-principle.md)

Article 2 of the Nationality Law provides: 中华人民共和国是统一的多民族的国家，各民族的人都具有中国国籍。

## Sources and scope

- The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10).
- Distinct from the existing `Nationality` modules; no duplication.
- Not covered: specific assessment of state structure and nationality of all ethnic groups.

## Boundaries proved by the model

- **Article 2**: the PRC is a unified multi-ethnic state ∧ all persons of all ethnic groups have PRC nationality.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“All persons of all ethnic groups have PRC nationality”**: relationship with naturalization and renunciation rules.
2. **“Unified multi-ethnic state”**: coordination with ethnic regional autonomy.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 2 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityMultiEthnicPrinciple` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityMultiEthnicPrinciple.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

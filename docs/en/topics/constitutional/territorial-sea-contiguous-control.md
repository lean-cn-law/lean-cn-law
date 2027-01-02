# Control rights in the contiguous zone: Territorial Sea and Contiguous Zone Law Art. 13

[中文](../../../topics/constitutional/territorial-sea-contiguous-control.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/TerritorialSea/ContiguousZoneControlRights.lean) · [Mapping](../../mapping/constitutional/territorial-sea-contiguous-control.md)

Article 13 of the Territorial Sea and Contiguous Zone Law provides: 中华人民共和国有权在毗连区内，为防止和惩处在其陆地领土、内水或者领海内违反有关安全、海关、财政、卫生或者入境出境管理的法律、法规的行为行使管制权。

## Sources and scope

- The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25).
- Distinct from the existing `TerritorialSea` modules; no duplication.
- Not covered: specific assessment of control rights and listed violations.

## Boundaries proved by the model

- **Article 13**: the PRC exercises control rights within the contiguous zone ∧ to prevent and punish violations of laws on security, customs, fiscal, sanitary or entry-exit administration in its land territory, internal waters or territorial sea.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Control rights”**: specific measures that may be taken.
2. **“Entry-exit administration”**: coordination with the Exit and Entry Administration Law.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 13 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ContiguousZoneControlRights` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.ContiguousZoneControlRights.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

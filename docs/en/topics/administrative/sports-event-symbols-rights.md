# Protection of sports event symbols and restrictions on collecting/disseminating on-site information: Sports Law Art. 52

[中文](../../../topics/administrative/sports-event-symbols-rights.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsEventSymbolsAndRights.lean) · [Mapping](../../mapping/administrative/sports-event-symbols-rights.md)

Article 52 of the Sports Law provides: 在中国境内举办的体育赛事，其名称、徽记、旗帜及吉祥物等标志按照国家有关规定予以保护。未经体育赛事活动组织者等相关权利人许可，不得以营利为目的采集或者传播体育赛事活动现场图片、音视频等信息。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of symbol protection rules and restrictions on collecting/disseminating on-site information.

## Boundaries proved by the model

- **Article 52**: event symbols protected per state rules ∧ no for-profit collection or dissemination of on-site pictures, audio/video without permission.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Relevant rights holders”**: scope of rights holders.
2. **“For profit”**: standards of determination and news reporting exceptions.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 52 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights.lean --check-downstream` generated 8 candidates (8 valid, 0 invalid), killed 8/8 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

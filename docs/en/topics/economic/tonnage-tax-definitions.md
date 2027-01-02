# Definitions: Ship Tonnage Tax Law Art. 21

[中文](../../../topics/economic/tonnage-tax-definitions.md) · [Lean model](../../../../CnLaw/Semantics/Economic/TonnageTax/Definitions.lean) · [Mapping](../../mapping/economic/tonnage-tax-definitions.md)

Article 21 of the Ship Tonnage Tax Law provides: 本法及所附《吨税税目税率表》下列用语的含义：净吨位，是指由船籍国（地区）政府签发或者授权签发的船舶吨位证明书上标明的净吨位。非机动船舶，是指自身没有动力装置，依靠外力驱动的船舶。非机动驳船，是指在船舶登记机关登记为驳船的非机动船舶。捕捞、养殖渔船，是指在中华人民共和国渔业船舶管理部门登记为捕捞船或者养殖船的船舶。拖船，是指专门用于拖（推）动运输船舶的专业作业船舶。吨税执照期限，是指按照公历年、日计算的期间。

## Sources and scope

- The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01).
- Distinct from the existing `TonnageTax` modules; no duplication.
- Not covered: specific assessment of each definition's content.

## Boundaries proved by the model

- **Article 21**: six statutory definitions (net tonnage, non-self-propelled ship, non-self-propelled barge, fishing/aquaculture vessel, tugboat, license period).

## Examples and boundaries

- Six-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Net tonnage”**: determination when certificate missing.
2. **“License period”**: Gregorian year/day calculation rules.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 21 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.TonnageTax.Definitions` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.Definitions.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

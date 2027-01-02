# Supporting documents for tax exemption or license period extension: Ship Tonnage Tax Law Art. 11

[中文](../../../topics/economic/tonnage-tax-exemption-certificates.md) · [Lean model](../../../../CnLaw/Semantics/Economic/TonnageTax/ExemptionCertificateRequirements.lean) · [Mapping](../../mapping/economic/tonnage-tax-exemption-certificates.md)

Article 11 of the Ship Tonnage Tax Law provides: 符合本法第九条第一款第五项至第九项、第十条规定的船舶，应当提供海事部门、渔业船舶管理部门等部门、机构出具的具有法律效力的证明文件或者使用关系证明文件，申明免税或者延长吨税执照期限的依据和理由。

## Sources and scope

- The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01).
- Distinct from the existing `TonnageTax` modules; no duplication.
- Not covered: specific assessment of ship qualification, supporting documents and stated grounds.

## Boundaries proved by the model

- **Article 11**: conforms to Article 9(1)(5)–(9) or Article 10 ∧ provides legally effective certificate or use-relationship document ∧ states basis and reasons for exemption or extension.

## Examples and boundaries

- Three-way conjunction: all necessary conditions established → established; any element explicitly negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Legally effective supporting documents”**: document types and issuing authority.
2. **“Use-relationship documents”**: subject of proof and review standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 11 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.TonnageTax.ExemptionCertificateRequirements` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.ExemptionCertificateRequirements.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

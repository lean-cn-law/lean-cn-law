# Declaration, license presentation and force majeure anchorage: Ship Tonnage Tax Law Art. 7

[中文](../../../topics/economic/tonnage-tax-declaration-formalities.md) · [Lean model](../../../../CnLaw/Semantics/Economic/TonnageTax/DeclarationAndLicenseFormalities.lean) · [Mapping](../../mapping/economic/tonnage-tax-declaration-formalities.md)

Article 7 of the Ship Tonnage Tax Law provides: 应税船舶在进入港口办理入境手续时，应当向海关申报纳税领取吨税执照，或者交验吨税执照（或者申请核验吨税执照电子信息）。应税船舶在离开港口办理出境手续时，应当交验吨税执照（或者申请核验吨税执照电子信息）。应税船舶负责人申领吨税执照时，应当向海关提供下列文件：（一）船舶国籍证书或者海事部门签发的船舶国籍证书收存证明；（二）船舶吨位证明。应税船舶因不可抗力在未设立海关地点停泊的，船舶负责人应当立即向附近海关报告，并在不可抗力原因消除后，依照本法规定向海关申报纳税。

## Sources and scope

- The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01).
- Distinct from the existing `TonnageTax` modules; no duplication.
- Not covered: specific assessment of entry/exit formalities, application documents, force majeure, reporting and declaration.

## Boundaries proved by the model

- **Article 7(1)**: entry formalities declaration/payment/license or verification ∧ exit formalities presentation or electronic verification.
- **Article 7(2)**: provides nationality certificate or deposit certificate ∧ ship tonnage certificate.
- **Article 7(3)**: force majeure anchorage at non-customs place ∧ immediate report to nearby customs ∧ declares and pays after elimination.

## Examples and boundaries

- Three paragraphs modelled separately, each a conjunction.

## Questions for legal review

1. **“Apply for electronic verification of license information”**: legal effect of electronic verification.
2. **“Force majeure”**: scope and reporting deadlines.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 7 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.TonnageTax.DeclarationAndLicenseFormalities` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.DeclarationAndLicenseFormalities.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

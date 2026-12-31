# Advance declaration guarantee and eligible collateral: Ship Tonnage Tax Law Art. 13

[中文](../../../topics/economic/tonnage-tax-advance-guarantee.md) · [Lean model](../../../../CnLaw/Semantics/Economic/TonnageTax/AdvanceDeclarationAndGuarantee.lean) · [Mapping](../../mapping/economic/tonnage-tax-advance-guarantee.md)

Article 13 of the Ship Tonnage Tax Law provides: 应税船舶到达港口前，经海关核准先行申报并办结出入境手续的，应税船舶负责人应当向海关提供与其依法履行吨税缴纳义务相适应的担保；应税船舶到达港口后，依照本法规定向海关申报纳税。下列财产、权利可以用于担保：（一）人民币、可自由兑换货币；（二）汇票、本票、支票、债券、存单；（三）银行、非银行金融机构的保函；（四）海关依法认可的其他财产、权利。

## Sources and scope

- The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01).
- Distinct from the existing `TonnageTax` modules; no duplication.
- Not covered: specific assessment of advance declaration approval, adequacy of guarantee, post-arrival declaration and eligible collateral.

## Boundaries proved by the model

- **Article 13(1)**: approved advance declaration and completed formalities ∧ adequate security ∧ declares and pays after arrival according to law.
- **Article 13(2)**: property or right falls within one of the four listed categories.

## Examples and boundaries

- Paragraph 1: three-way conjunction; paragraph 2: four-way disjunction.

## Questions for legal review

1. **“Adequate security”**: amount and form of security.
2. **“Other property or rights”**: standards for customs recognition.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 13 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.TonnageTax.AdvanceDeclarationAndGuarantee` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.AdvanceDeclarationAndGuarantee.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

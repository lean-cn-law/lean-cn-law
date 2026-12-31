# Civil, public security and criminal liability: Sports Law Art. 119

[中文](../../../topics/administrative/sports-legal-liability.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/LegalLiability.lean) · [Mapping](../../mapping/administrative/sports-legal-liability.md)

Article 119 of the Sports Law provides: 违反本法规定，造成财产损失或者其他损害的，依法承担民事责任；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of violations, damage, public security violations and crimes.

## Boundaries proved by the model

- **Civil liability branch**: violates this Law causing property loss or other damage ∧ bears civil liability according to law.
- **Public security branch**: constitutes violation of public security administration ∧ public security penalty by public security organ according to law.
- **Criminal liability branch**: constitutes crime ∧ criminal liability pursued according to law.

## Examples and boundaries

- Three independent branches are verified separately; not conjoined as simultaneous requirements.

## Questions for legal review

1. **“Other damage”**: scope of damage.
2. **Concurrence of branches**: coordination where one act triggers multiple liabilities.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 119 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.LegalLiability` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.LegalLiability.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

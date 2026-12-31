# Preservation of diplomatic missions' and foreign officials' privileges and immunities: Foreign State Immunity Law Art. 20

[中文](../../../topics/constitutional/foreign-state-immunity-diplomatic-savings.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Immunity/DiplomaticAndStateOfficialImmunitySavings.lean) · [Mapping](../../mapping/constitutional/foreign-state-immunity-diplomatic-savings.md)

Article 20 of the Foreign State Immunity Law provides: 本法规定不影响外国的外交代表机构、领事机构、特别使团、驻国际组织代表团、派往国际会议的代表团及上述机构的有关人员根据中华人民共和国的法律、中华人民共和国缔结或者参加的国际条约享有的特权与豁免。本法规定不影响外国国家元首、政府首脑、外交部长及其他具有同等身份的官员根据中华人民共和国的法律、中华人民共和国缔结或者参加的国际条约以及国际习惯享有的特权与豁免。

## Sources and scope

- The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01).
- Distinct from the existing `Immunity` modules; no duplication.
- Not covered: specific assessment of institution/personnel scope, bases of privileges and immunities, and non-affection by this Law.

## Boundaries proved by the model

- **Article 20(1)**: foreign diplomatic missions etc. and personnel ∧ privileges and immunities under PRC law and international treaties unaffected by this Law.
- **Article 20(2)**: foreign heads of state etc. ∧ privileges and immunities under PRC law, international treaties and customary international law unaffected by this Law.

## Examples and boundaries

- Two paragraphs modelled separately, each a two-way conjunction.

## Questions for legal review

1. **“Officials of equivalent status”**: scope of persons.
2. **“Customary international law”**: proof of customary content.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 20 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.Immunity.DiplomaticAndStateOfficialImmunitySavings` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.DiplomaticAndStateOfficialImmunitySavings.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

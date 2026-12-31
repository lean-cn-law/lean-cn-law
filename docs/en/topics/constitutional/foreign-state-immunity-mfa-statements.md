# Certificates and opinions of the Ministry of Foreign Affairs: Foreign State Immunity Law Art. 19

[中文](../../../topics/constitutional/foreign-state-immunity-mfa-statements.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Immunity/ForeignMinistryStatements.lean) · [Mapping](../../mapping/constitutional/foreign-state-immunity-mfa-statements.md)

Article 19 of the Foreign State Immunity Law provides: 中华人民共和国外交部就以下有关国家行为的事实问题出具的证明文件，中华人民共和国的法院应当采信：（一）案件中的相关国家是否构成本法第二条第一项中的外国主权国家；（二）本法第十七条规定的外交照会是否送达以及何时送达；（三）其他有关国家行为的事实问题。对于前款以外其他涉及外交事务等重大国家利益的问题，中华人民共和国外交部可以向中华人民共和国的法院出具意见。

## Sources and scope

- The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01).
- Distinct from the existing `Immunity` modules; no duplication.
- Not covered: specific assessment of MFA certificates, admission duty, major national interest matters and opinions.

## Boundaries proved by the model

- **Article 19(1)**: MFA issues certificates on listed state-act fact questions ∧ PRC courts shall admit them.
- **Article 19(2)**: other matters involving diplomatic affairs or major national interests ∧ MFA may issue opinions to PRC courts.

## Examples and boundaries

- Two paragraphs modelled separately, each a two-way conjunction.

## Questions for legal review

1. **“Factual questions concerning state acts”**: distinction between facts and legal judgments.
2. **“Major national interest matters”**: scope and effect of opinions.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 19 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.Immunity.ForeignMinistryStatements` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.ForeignMinistryStatements.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

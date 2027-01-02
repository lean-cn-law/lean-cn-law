# Default judgment and appeal period: Foreign State Immunity Law Art. 18

[中文](../../../topics/constitutional/foreign-state-immunity-default-judgment.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Immunity/DefaultJudgmentAndAppeal.lean) · [Mapping](../../mapping/constitutional/foreign-state-immunity-default-judgment.md)

Article 18 of the Foreign State Immunity Law provides: 经送达完成，外国国家未在中华人民共和国的法院指定期限内出庭的，法院应当主动查明该外国国家是否享有管辖豁免。对于外国国家在中华人民共和国的法院不享有管辖豁免的案件，法院可以缺席判决，但应当在诉讼文书送达之日的六个月以后。中华人民共和国的法院对外国国家作出的缺席判决，应当按照本法第十七条的规定送达。外国国家对中华人民共和国的法院缺席判决提起上诉的期限为六个月，从判决书送达之日起计算。

## Sources and scope

- The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01).
- Distinct from the existing `Immunity` modules; no duplication.
- Not covered: specific assessment of service, appearance, immunity ascertainment, default judgment conditions and appeal period.

## Boundaries proved by the model

- **Article 18(1)**: service completed ∧ fails to appear within designated period ∧ ex officio immunity ascertainment ∧ no jurisdictional immunity ∧ may enter default judgment ∧ six months after service (months ≥ 6).
- **Article 18(2)**: court enters default judgment ∧ served per Article 17.
- **Article 18(3)**: foreign state appeals default judgment ∧ within six months from service of judgment (months ≤ 6).

## Examples and boundaries

- Six-month boundary: Article 18(1) months = 6 established, 5 negated; Article 18(3) months = 6 established, 7 negated.

## Questions for legal review

1. **“Designated period”**: determination of the court-designated appearance period.
2. **“After six months”**: starting day and period calculation rules.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 18 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.Immunity.DefaultJudgmentAndAppeal` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.DefaultJudgmentAndAppeal.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

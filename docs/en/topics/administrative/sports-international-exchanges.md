# Foreign sports exchanges: Sports Law Art. 14

[中文](../../../topics/administrative/sports-international-exchanges.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/InternationalExchanges.lean) · [Mapping](../../mapping/administrative/sports-international-exchanges.md)

Article 14 of the Sports Law provides: 国家鼓励开展对外体育交往，弘扬奥林匹克精神，支持参与国际体育运动。对外体育交往坚持独立自主、平等互利、相互尊重的原则，维护国家主权、安全、发展利益和尊严，遵守中华人民共和国缔结或者参加的国际条约。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of principles and treaty obligations.

## Boundaries proved by the model

- **Article 14**: encourage foreign sports exchanges ∧ carry forward Olympic spirit ∧ support international sports participation ∧ adhere to independence, equality, mutual benefit, mutual respect ∧ safeguard sovereignty, security, development interests and dignity ∧ comply with concluded or acceded international treaties.

## Examples and boundaries

- Six-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Mutual respect” principle**: scope of application.
2. **“International treaties concluded or acceded to”**: scope and effect of treaties.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 14 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.InternationalExchanges` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.InternationalExchanges.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

# Adoption, revocation request and binding effect of creditors' meeting resolutions: Enterprise Bankruptcy Law Art. 64

[中文](../../../topics/civil-commercial/bankruptcy-creditors-resolution-effects.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/CreditorsMeetingResolutionEffects.lean) · [Mapping](../../mapping/civil-commercial/bankruptcy-creditors-resolution-effects.md)

Article 64 of the Enterprise Bankruptcy Law provides: 债权人会议的决议，由出席会议的有表决权的债权人过半数通过，并且其所代表的债权额占无财产担保债权总额的二分之一以上。但是，本法另有规定的除外。债权人认为债权人会议的决议违反法律规定，损害其利益的，可以自债权人会议作出决议之日起十五日内，请求人民法院裁定撤销该决议，责令债权人会议依法重新作出决议。债权人会议的决议，对于全体债权人均有约束力。

## Sources and scope

- The Enterprise Bankruptcy Law of the PRC (`cn_03_020`, adopted 2006-08-27, effective 2007-06-01).
- Distinct from the existing `Bankruptcy` modules; no duplication.
- Not covered: specific assessment of majority, claim proportion, illegality/harm claims, 15-day period, revocation/re-decision and binding effect; the “unless otherwise provided” exception is outside the model.

## Boundaries proved by the model

- **Article 64(1)**: passed by majority of voting creditors present ∧ represented claims at least half of total unsecured claims.
- **Article 64(2)**: believes resolution violates law and harms interests ∧ requests revocation within 15 days ∧ court revokes and orders re-decision.
- **Article 64(3)**: resolution of creditors' meeting is binding on all creditors.

## Examples and boundaries

- Three paragraphs modelled separately; main models are conjunctions.

## Questions for legal review

1. **“Unless this Law otherwise provides”**: scope of exceptions.
2. **“Harms its interests”**: subjects of revocation requests and review standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 64 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.CreditorsMeetingResolutionEffects` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.CreditorsMeetingResolutionEffects.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

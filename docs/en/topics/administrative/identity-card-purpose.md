# Legislative purpose: Resident Identity Card Law Art. 1

[中文](../../../topics/administrative/identity-card-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IdentityCard/Purpose.lean) · [Mapping](../../mapping/administrative/identity-card-purpose.md)

Article 1 of the Resident Identity Card Law provides: 为了证明居住在中华人民共和国境内的公民的身份，保障公民的合法权益，便利公民进行社会活动，维护社会秩序，制定本法。

## Sources and scope

- The Resident Identity Card Law of the PRC (`cn_04_042`, amended 2011-10-29, effective 2012-01-01).
- Distinct from the existing `IdentityCard` modules; no duplication.
- Not covered: specific assessment of the four purposes.

## Boundaries proved by the model

- **Article 1**: prove identity of citizens residing in the PRC ∧ protect citizens' lawful rights and interests ∧ facilitate citizens' social activities ∧ maintain social order.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Prove identity”**: scope of identity-proving uses.
2. **“Social activities”**: concretization of facilitation measures.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 1 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.IdentityCard.Purpose` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.IdentityCard.Purpose.lean --check-downstream` generated 13 candidates (13 valid, 0 invalid), killed 13/13 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

# Legislative purpose: Foreign-Related Civil Relations Law Art. 1

[中文](../../../topics/procedural/foreign-related-civil-law-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/ForeignRelated/Purpose.lean) · [Mapping shard](../../mapping/procedural/foreign-related-civil-law-purpose.md)

Article 1 of the Law on the Application of Laws to Foreign-Related Civil Relations provides that the Law is enacted to clarify the law applicable to foreign-related civil relations, reasonably resolve foreign-related civil disputes, and safeguard the lawful rights and interests of the parties.

## Source and scope

- PRC Law on the Application of Laws to Foreign-Related Civil Relations (`cn_03_022`, adopted 2010-10-28, effective 2011-04-01).
- The existing `GeneralProvisions` module does not include Art. 1; this module does not duplicate it.
- Not included: realisation and specific findings on the three purposes.

## Boundary checked by the model

- **Art. 1**: clarify the law applicable to foreign-related civil relations ∧ reasonably resolve foreign-related civil disputes ∧ safeguard the lawful rights and interests of the parties.

## Examples and boundaries

- Holds when all three purposes hold; negated when any purpose is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Clarify the law applicable to foreign-related civil relations"**: normative effect of a purpose provision.
2. **"Reasonably resolve" and "lawful rights and interests"**: role in interpretation and application.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.ForeignRelated.Purpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/ForeignRelated/Purpose.lean --check-downstream`: 9 candidates (9 valid, 0 invalid), 9/9 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

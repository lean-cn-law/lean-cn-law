# Retroactive effect of patent invalidation and restitution: Patent Law Art. 47

[中文](../../../topics/civil-commercial/patent-invalidation-retroactivity.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentInvalidationRetroactivity.lean) · [Mapping shard](../../mapping/civil-commercial/patent-invalidation-retroactivity.md)

Article 47 has three paragraphs covering non-existence ab initio of invalidated patents, no retroactive effect of invalidation decisions with bad-faith compensation, and restitution under fairness.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `PatentInvalidation` or `PatentInvalidationProcedure` modules.
- Not included: specific findings on invalidation, bad faith, loss, fairness and restitution scope.

## Boundary checked by the model

- **Art. 47 para. 1**: where a patent is declared invalid, it is deemed never to have existed.
- **Art. 47 para. 2 (first sentence)**: no retroactive effect on executed judgments/mediation, performed dispute decisions, performed licence/assignment contracts.
- **Art. 47 para. 2 (proviso)**: compensation for losses caused by patentee bad faith.
- **Art. 47 para. 3**: where not returning damages, royalties or assignment fees obviously violates fairness, all or part must be returned.

## Examples and boundaries

- Conditional norms: an unestablished condition is treated as not triggered and holds; an established condition with consequence holds; an established condition without consequence is negated; undetermined facts propagate under strong Kleene semantics.
- Para. 2 first sentence: holds where all three have no retroactive effect; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"No retroactive effect" in para. 2**: whether it extends to unperformed licence contracts or pending litigation.
2. **"Bad faith" in para. 2 proviso**: criteria for subjective bad faith and burden of proof for loss.
3. **"Obviously violates fairness" in para. 3**: determining authority and restitution proportion.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 47 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentInvalidationRetroactivity`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentInvalidationRetroactivity.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

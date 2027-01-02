# Penalties for public order violations and failure to apply or comply with permission: Assembly Law Art. 28

[中文](../../../topics/constitutional/assembly-public-order-permit-penalties.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/PublicOrderAndPermitPenalties.lean) · [Mapping shard](../../mapping/constitutional/assembly-public-order-permit-penalties.md)

Article 28 of the Law on Assemblies, Processions and Demonstrations provides for penalties for public order violations, and for police warning or detention of up to 15 days where an activity is held without application, permission is denied, or the permitted terms are not followed while ignoring a stop order.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on public order violations, circumstances, responsible persons and penalties; "up to 15 days" uses exact integer days; "may impose" is discretionary.

## Boundary checked by the model

- **Art. 28(1)**: holds assembly, procession or demonstration ∧ public order violation ∧ punished according to law.
- **Art. 28(2)**: holds activity ∧ (no application or permission denied ∨ deviates from permitted terms and ignores stop) ∧ detention ≤ 15 days ∧ warning or detention imposed.

## Examples and boundaries

- Detention day 15 holds, day 16 negated; any one circumstance suffices for the circumstance element.
- Grounds requirement: holds if either no application/permission-denied or deviation-with-ignoring-stop holds; negated if both negated; undetermined if neither holds and some ground undetermined; with the holding, 15-day cap and penalty requirements, any common requirement negated → negated.

## Questions for legal review

1. **"Ignores stop order"**: who orders a stop and evidence.
2. **"Persons in charge and directly responsible persons"**: scope.
3. **Discretion between warning and detention**: discretion benchmarks.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 28 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.PublicOrderAndPermitPenalties`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/PublicOrderAndPermitPenalties.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

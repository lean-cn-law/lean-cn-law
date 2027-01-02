# Penalties for disrupting, attacking or destroying lawfully held activities: Assembly Law Art. 30

[中文](../../../topics/constitutional/assembly-disruption-penalties.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/DisruptionPenalties.lean) · [Mapping shard](../../mapping/constitutional/assembly-disruption-penalties.md)

Article 30 of the Law on Assemblies, Processions and Demonstrations provides that police may impose a warning or detention of up to 15 days for disrupting, attacking or otherwise destroying a lawfully held assembly, procession or demonstration, and criminal liability under the Criminal Law where circumstances are serious and a crime is constituted.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- The clauses are modeled separately and share the complete quotation of Art. 30.
- Not included: specific findings on lawful holding, disruption, serious circumstances, crime and criminal liability; "up to 15 days" uses exact integer days; "may impose" is discretionary.

## Boundary checked by the model

- **Administrative liability**: lawfully held ∧ disrupts, attacks or otherwise destroys ∧ detention ≤ 15 days ∧ warning or detention imposed.
- **Criminal liability**: lawfully held ∧ disrupts, attacks or otherwise destroys ∧ serious circumstances constituting crime ∧ criminal liability pursued according to law.

## Examples and boundaries

- Detention day 15 holds, day 16 negated; criminal liability holds when all four requirements hold; negated when any is negated.

## Questions for legal review

1. **"Disrupt, attack or otherwise destroy"**: types of conduct.
2. **"Serious circumstances constituting a crime"**: link with criminal offences.
3. **Relationship between administrative detention and criminal liability**: concurrent handling.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 30 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.DisruptionPenalties`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/DisruptionPenalties.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

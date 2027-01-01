# Scope, definitions and exclusions: Assembly Law Art. 2

[中文](../../../topics/constitutional/assembly-scope-definitions.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/ScopeAndDefinitions.lean) · [Mapping shard](../../mapping/constitutional/assembly-scope-definitions.md)

Article 2 of the Law on Assemblies, Processions and Demonstrations sets out the territorial scope, definitions of assembly, procession and demonstration, and three excluded categories of activity.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- The five paragraphs are modeled separately without duplication.
- Not included: specific findings on activity nature, "normal" or "traditional".

## Boundary checked by the model

- **Art. 2(1)**: within PRC territory ∧ holds assembly, procession or demonstration.
- **Art. 2(2)**: gathers in open-air public place ∧ expresses opinions or wishes.
- **Art. 2(3)**: marches in order on public roads or open-air public places ∧ expresses common wishes.
- **Art. 2(4)**: in open-air public places or public roads by assembly, procession, sit-in or similar ∧ expresses demands, protests, support or solidarity.
- **Art. 2(5)**: one of entertainment/sports, normal religious or traditional folk custom activity → Law does not apply.

## Examples and boundaries

- Paragraphs 1–4 are two-requirement conjunctions; paragraph 5 is a three-way disjunction, negated when all three are negated.

## Questions for legal review

1. **"Open-air public place" and "public road"**: scope.
2. **"Normal religious activity" and "traditional folk custom activity"**: criteria.
3. **Forms of demonstration**: boundary of sit-ins and similar methods.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 2 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.ScopeAndDefinitions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/ScopeAndDefinitions.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

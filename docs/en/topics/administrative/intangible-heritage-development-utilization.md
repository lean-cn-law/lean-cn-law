# Rational utilisation, support and tax preferences: Intangible Cultural Heritage Law Art. 37

[中文](../../../topics/administrative/intangible-heritage-development-utilization.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/DevelopmentAndUtilization.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-development-utilization.md)

Article 37 of the Intangible Cultural Heritage Law provides for rational development and utilisation of heritage resources, support for transmitters and protection of objects and places, and local government support and tax preferences.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- The paragraphs and clauses are modeled separately; the two models of paragraph 3 share its complete quotation.
- Not included: specific findings on facts and legal concepts.

## Boundary checked by the model

- **Art. 37(1)**: gives play to special resource advantages ∧ effective protection basis ∧ rationally develops cultural products and services.
- **Art. 37(2)**: develops and utilises representative items ∧ supports representative transmitters ∧ protects objects and places.
- **Art. 37(3) first sentence**: county-level or above local government ∧ supports rational-utilisation units.
- **Art. 37(3) second sentence**: unit rationally utilises representative item ∧ enjoys tax preferences per law.

## Examples and boundaries

- Holds when all conjunctive requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"On the basis of effective protection"**: boundary between protection and utilisation.
2. **"Rational utilisation"**: criteria and supervision.
3. **"Tax preferences"**: taxes and forms of preference.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 37 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.DevelopmentAndUtilization`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/DevelopmentAndUtilization.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

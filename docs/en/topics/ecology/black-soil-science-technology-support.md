# Science and technology support for black soil protection: Black Soil Protection Law Art. 11

[中文](../../../topics/ecology/black-soil-science-technology-support.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/ScienceAndTechnologySupport.lean) · [Mapping shard](../../mapping/ecology/black-soil-science-technology-support.md)

Article 11 has four paragraphs covering S&T support, technical training and guidance, encouraging technical services, and international cooperation and exchange.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on S&T support, training/guidance, technical services and international cooperation.

## Boundary checked by the model

- **Art. 11 para. 1**: strengthen S&T support capacity ∧ key support for innovation ∧ encourage universities/research/extension institutions to collaborate ∧ county-level and above governments encourage research and application of results.
- **Art. 11 para. 2**: technical training ∧ guidance services.
- **Art. 11 para. 3**: encourage enterprises, universities, vocational schools, research institutions, societies, cooperatives, service organizations and technicians to carry out services ∧ services related to black soil protection.
- **Art. 11 para. 4**: support international cooperation ∧ support international exchange.

## Examples and boundaries

- Each paragraph holds where all listed items hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Key support field" in para. 1**: support methods and alignment with fiscal S&T investment.
2. **Encouraging norm in para. 3**: whether service providers enjoy policy incentives.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 11 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.ScienceAndTechnologySupport`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/ScienceAndTechnologySupport.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

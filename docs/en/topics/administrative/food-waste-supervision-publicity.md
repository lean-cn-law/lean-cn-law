# Supervision, social co-governance and publicity/education (Arts. 17–21, 23): Anti-Food Waste Law thematic batch

[中文](../../../topics/administrative/food-waste-supervision-publicity.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/FoodWaste/SupervisionAndPublicity.lean) · [Mapping shard](../../mapping/administrative/food-waste-supervision-publicity.md)

This thematic batch covers supervision/talks/rectification, organ canteen evaluation, industry and consumer associations, spiritual-civilisation publicity, school education and food donation.

## Source and scope

- PRC Anti-Food Waste Law (`cn_04_074`, adopted and effective 2021-04-29).
- Does not duplicate existing modules or the previous two batches; covers 6 articles with 14 models.
- Exclusions: Art. 22 already modelled on main; Arts. 24–27, 31–32 left for the next batch.

## Boundary checked by the model

- **Art. 17**: establish supervision/inspection mechanism and urge rectification; talk for serious waste (authorisation) and immediate rectification after talk (conditional norm).
- **Art. 18**: organ canteen evaluation/notification system, inclusion in energy/resource assessment and economical organ creation.
- **Art. 19**: industry association self-discipline, group standards, publicity, monitoring/evaluation/annual disclosure/support/supervision; consumer association education.
- **Art. 20**: units' spiritual-civilisation creation, evaluation/conventions/norms, publicity/education, clean plate action, dietary culture; county-level and above governments' continuous publicity and food security publicity week.
- **Art. 21**: education authority guidance/urging; school national-condition education, curriculum integration, special activities, habit cultivation, supervision mechanism and rewards/punishments.
- **Art. 23**: donation demand matching, guided donation, timely receipt/distribution; state encouragement and network platform building.

## Examples and boundaries

- Conjunctive models hold where all listed items hold; negated where any is negated; undetermined where any is undetermined.
- Art. 17 para. 2 two conditional norms: no serious waste or no talk is treated as not triggered and holds; established condition with consequence holds; established condition with failed consequence is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Regulatory talk" in Art. 17**: subjects, procedure and consequences of non-rectification.
2. **Industry association monitoring/evaluation in Art. 19**: data sources, methodology and annual disclosure responsibility.
3. **School reward/punishment measures in Art. 21**: authority and protection of student rights.
4. **Food donation in Art. 23**: allocation of food safety liability and scope of donated food.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 17–21, 23 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.FoodWaste.SupervisionAndPublicity`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All 14 models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/SupervisionAndPublicity.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

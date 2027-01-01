# Civilian firearms manufacture, distribution and use management (Arts. 16, 17, 18, 21, 22, 24): Firearms Control Law thematic batch

[中文](../../../topics/administrative/firearms-civilian-manufacture.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/FirearmsControl/CivilianFirearms.lean) · [Mapping shard](../../mapping/administrative/firearms-civilian-manufacture.md)

This thematic batch covers civilian firearms quota management, manufacture/distribution constraints, technical standards/marking and closed management, R&D/type approval, prohibition of imitation firearms, and user requirements.

## Source and scope

- PRC Firearms Control Law (`cn_04_030`, amended and effective 2015-04-24).
- Does not duplicate existing `FirearmsControl.*` modules or the Chapter 1 batch; covers 6 articles with 9 models.
- Not included: Arts. 39–42, 45–50 left for later batches.

## Boundary checked by the model

- **Art. 16**: quota management; annual manufacture quota proposed by State Council forestry/sports and provincial public security organs, determined and unified serials compiled/issued by State Council public security department; annual distribution quota proposed, determined and issued.
- **Art. 17**: do not exceed quota, hand all to designated distributors, no direct sale, distribute designated enterprises' firearms within quota.
- **Art. 18**: strict national technical standards, no performance/structure alteration, cast factory name/type code/unified serial, no unnumbered/duplicated/fake serials; closed management, security measures, prevent loss.
- **Art. 21**: State Council relevant business department with public security department organises and implements R&D and type approval.
- **Art. 22**: prohibit manufacturing and selling imitation firearms.
- **Art. 24**: users master performance, comply with regulations, lawful/safe use; official firearm users specialized training.

## Examples and boundaries

- Conjunctive models hold where all listed items hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **Quota determination procedure in Art. 16**: adjustment and publicity mechanism.
2. **"Technical standards" in Art. 18**: specific national standards and serial compilation rules.
3. **"Imitation firearms" in Art. 22**: boundary with firearms identification standards and toy guns.
4. **"Specialized training" in Art. 24**: provider, content and assessment.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 16, 17, 18, 21, 22, 24 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.FirearmsControl.CivilianFirearms`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All nine models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/CivilianFirearms.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

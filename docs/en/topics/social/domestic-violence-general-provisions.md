# Anti-Domestic Violence Law General Provisions (Arts. 1–6): Chapter batch

[中文](../../../topics/social/domestic-violence-general-provisions.md) · [Lean model](../../../../CnLaw/Semantics/Social/DomesticViolence/GeneralProvisions.lean) · [Mapping shard](../../mapping/social/domestic-violence-general-provisions.md)

This chapter batch covers Chapter 1 General Provisions Arts. 1–6 of the Anti-Domestic Violence Law with 15 models, including legislative purposes, the definition of domestic violence, mutual assistance and shared responsibility, prohibition of any form of DV, government body duties, funding, working principles and publicity/education duties.

## Source and scope

- PRC Anti-Domestic Violence Law (`cn_06_023`, adopted 2015-12-27, effective 2016-03-01).
- Does not duplicate existing `DomesticViolence.*`, `FamilyViolence.*`, `ProtectionOrders.*` or the in-flight Arts. 8–12 PR; covers 6 articles with 15 models.
- Not included: Arts. 7–38; Arts. 8–12 have an in-flight PR, and Arts. 19, 22, 27, 29, 32, 35–38 remain for later batches.

## Boundary checked by the model

- **Art. 1**: all four legislative purposes must hold.
- **Art. 2**: three elements — between family members, listed/similar means, physical/mental harm; incomplete elements mean not triggered.
- **Art. 3**: mutual help/care/harmony/family obligations; shared state/society/family responsibility; prohibition of any form of DV.
- **Art. 4**: county-level or above women/children work body duties; listed actors' lawful work; funding guarantee by governments at all levels.
- **Art. 5**: prevention first and combining education/correction/punishment; respecting victim wishes and privacy; special protection where a specified group member has suffered domestic violence.
- **Art. 6**: state publicity/education; trade union/CYL/Women's Federation/Disabled Persons' Federation publicity within scope; media publicity; school/kindergarten education.

## Examples and boundaries

- Conjunctive models hold where all items hold; negated where any is negated; undetermined where any is undetermined.
- Conditional models are not triggered (established) where the actor or trigger fact is negated, negated where the actor holds and the duty is not performed, and undetermined where facts are undetermined. Art. 5(3) requires both the special-group status and the fact of having suffered domestic violence; either being negated or undetermined prevents a triggered obligation.

## Questions for legal review

1. **"Etc." means in Art. 2**: scope of DV means and physical/mental harm.
2. **Shared responsibility in Art. 3(2)**: allocation among state, society and family.
3. **Body duties in Art. 4**: specific competence boundaries of women/children work bodies and relevant departments.
4. **Special groups in Art. 5(3)**: special protection measures and identification standards.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 1–6 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.DomesticViolence.GeneralProvisions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All 15 models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/DomesticViolence/GeneralProvisions.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

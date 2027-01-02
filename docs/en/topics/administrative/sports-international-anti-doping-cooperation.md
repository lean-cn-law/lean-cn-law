# International anti-doping cooperation: Sports Law Art. 60

[中文](../../../topics/administrative/sports-international-anti-doping-cooperation.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/InternationalAntiDopingCooperation.lean) · [Mapping](../../mapping/administrative/sports-international-anti-doping-cooperation.md)

Article 60 of the Sports Law provides: 国家根据缔结或者参加的有关国际条约，开展反兴奋剂国际合作，履行反兴奋剂国际义务。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of relevant treaties, international cooperation and international obligations.

## Boundaries proved by the model

- **Article 60**: conduct international anti-doping cooperation per concluded or acceded treaties ∧ fulfill international anti-doping obligations.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Relevant international treaties concluded or acceded to”**: list and effect of treaties.
2. **“Fulfill international obligations”**: domestic implementation mechanism.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 60 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.InternationalAntiDopingCooperation` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.InternationalAntiDopingCooperation.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

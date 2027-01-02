# Opening measures, preferential treatment and subsidies for public sports venues: Sports Law Art. 84

[中文](../../../topics/administrative/sports-public-venue-opening.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/PublicVenueOpening.lean) · [Mapping](../../mapping/administrative/sports-public-venue-opening.md)

Article 84 of the Sports Law provides: 公共体育场地设施管理单位应当公开向社会开放的办法，并对未成年人、老年人、残疾人等实行优惠。免费和低收费开放的体育场地设施，按照有关规定享受补助。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of opening measures, preferential groups and subsidies.

## Boundaries proved by the model

- **Article 84**: disclose measures for opening to society ∧ provide preferential treatment to minors, the elderly, persons with disabilities and others ∧ free and low-fee venues enjoy subsidies per relevant provisions.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Measures for opening to the public”**: form and content of disclosure.
2. **“Preferential treatment”**: preferential rate and certification.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 84 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.PublicVenueOpening` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PublicVenueOpening.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

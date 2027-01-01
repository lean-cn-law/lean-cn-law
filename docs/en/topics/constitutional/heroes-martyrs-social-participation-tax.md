# Social participation in protection and tax preference for donations: Heroes and Martyrs Protection Law Art. 20

[中文](../../../topics/constitutional/heroes-martyrs-social-participation-tax.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/SocialParticipationAndTaxPreference.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-social-participation-tax.md)

Article 20 of the Law provides for social participation and tax preference for donations.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on public welfare activities, participation, donations and tax preference.

## Boundary checked by the model

- **Paragraph 1**: encourage participation through public welfare activities ∧ participate in protection work.
- **Paragraph 2**: not donate for protection ∨ enjoy tax preference per law.

## Examples and boundaries

- Paragraph 1 is a conjunction of two; paragraph 2 conditional: holds where condition negated or preference applies; negated where condition holds without preference; undetermined where condition undetermined without preference.

## Questions for legal review

1. **"And other public welfare activities"**: scope.
2. **"Enjoy tax preference according to law"**: tax basis and rate.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 20 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.SocialParticipationAndTaxPreference`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/SocialParticipationAndTaxPreference.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

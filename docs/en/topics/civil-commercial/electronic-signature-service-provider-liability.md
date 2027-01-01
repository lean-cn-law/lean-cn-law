# Correction order, license revocation, ten-year ban and announcement for provider violations: Electronic Signature Law Art. 31

[中文](../../../topics/civil-commercial/electronic-signature-service-provider-liability.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/ServiceProviderLiability.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-service-provider-liability.md)

Article 31 of the Law provides for correction orders, license revocation, ten-year bans and announcement/notification for three types of violations.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on violations, orders, revocation, personnel and announcement.

## Boundary checked by the model

- **Three violations**: non-compliance, failure to preserve information, other illegal acts — any one.
- **Correction order**: State Council information industry department orders correction.
- **Revocation**: failure to correct → license revoked.
- **Ten-year ban**: ban years for directly responsible personnel ≥ 10.
- **Announcement**: announced and industry/commerce department notified after revocation.

## Examples and boundaries

- Any violation establishes; all negated gives negated.
- Ban boundary: year 10 holds, year 9 negated, year 11 holds.

## Questions for legal review

1. **"Other illegal acts"**: scope of catch-all.
2. **"Directly responsible supervisors and other directly responsible personnel"**: scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 31 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/ServiceProviderLiability.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

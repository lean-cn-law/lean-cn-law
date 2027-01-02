# Legislative purpose: Notary Law Art. 1

[中文](../../../topics/administrative/notarization-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/NotarizationPurpose.lean) · [Mapping](../../mapping/administrative/notarization-purpose.md)

Article 1 of the Notary Law provides: 为规范公证活动，保障公证机构和公证员依法履行职责，预防纠纷，保障自然人、法人或者其他组织的合法权益，制定本法。

## Sources and scope

- The Notary Law of the PRC (`cn_04_047`, amended 2017-09-01, effective 2018-01-01).
- Distinct from the existing `LawyersAndNotarization` / `Notarization` modules; no duplication.
- Not covered: specific assessment of the four purposes.

## Boundaries proved by the model

- **Article 1**: regulate notarization activities ∧ safeguard notary institutions and notaries in performing duties according to law ∧ prevent disputes ∧ protect lawful rights and interests of natural persons, legal persons and other organizations.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Prevent disputes”**: boundaries of notarization's preventive function.
2. **“Lawful rights and interests”**: scope of protected subjects.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 1 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose.lean --check-downstream` generated 13 candidates (13 valid, 0 invalid), killed 13/13 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

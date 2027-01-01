# Equality in the application of law: Criminal Law Art. 4

[中文](../../../topics/criminal/criminal-equality-before-law.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/EqualityBeforeLawCrime.lean) · [Mapping](../../mapping/criminal/criminal-equality-before-law.md)

Article 4 of the Criminal Law provides: the law applies equally to any person who commits a crime. No one is allowed to have privileges beyond the law.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 4.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “any person commits a crime”, “equal application of law” and “privilege beyond law”; Articles 3, 5 and the elements of specific offences.

## Boundaries proved by the model

- **Article 4 para. 1 (equal application)**: any person commits a crime → equal application of law applies (no distinction based on status).
- **Article 4 para. 2 (no privilege beyond law)**: no privilege beyond law → para. 2 requirement satisfied; holding such privilege violates the paragraph.

## Examples and boundaries

- Para. 1: commission by any person established → application established; negated → negated.
- Para. 2: privilege negated → requirement established; privilege established → requirement negated (violated).

## Questions for legal review

1. **“Equal application of law”**: specific requirements (conviction, sentencing, execution).
2. **“Privilege beyond law”**: scope.
3. **Relation to Articles 3 and 5**: modeled separately.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 4 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EqualityBeforeLawCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.EqualityBeforeLawCrime.lean --check-downstream` generated 4 candidates (4 valid, 0 invalid), killed 4/4 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

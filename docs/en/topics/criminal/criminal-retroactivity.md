# Retroactivity (old law with lighter-new-law exception): Criminal Law Art. 12

[中文](../../../topics/criminal/criminal-retroactivity.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/RetroactivityCrime.lean) · [Mapping](../../mapping/criminal/criminal-retroactivity.md)

Article 12 of the Criminal Law provides: 中华人民共和国成立以后本法施行以前的行为，如果当时的法律不认为是犯罪的，适用当时的法律；如果当时的法律认为是犯罪的，依照本法总则第四章第八节的规定应当追诉的，按照当时的法律追究刑事责任，但是如果本法不认为是犯罪或者处刑较轻的，适用本法。本法施行以前，依照当时的法律已经作出的生效判决，继续有效。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 12.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “the law at the time”, “prosecutable under Section 8 of Chapter IV”, “lighter punishment” and “legally effective judgment”.

## Boundaries proved by the model

- **Article 12 para. 1 sentence 1 (old law not crime)**: act after founding and before effective date ∧ old law did not deem it crime → old law applies.
- **Article 12 para. 1 sentence 2 (old law with lighter-new-law exception)**: act after founding and before effective date ∧ old law deemed it crime ∧ prosecutable under Section 8 ∧ new law deems not crime or lighter → new law applies; otherwise → old law applies; the tiers are exclusive.
- **Article 12 para. 2 (final judgments remain valid)**: legally effective judgment before effective date under then-applicable law → remains valid.

## Examples and boundaries

- Exclusivity: when the new-law-lighter condition holds, the old-law tier is negated; when undetermined, both tiers are undetermined.

## Questions for legal review

1. **“The law at the time”**: scope (including judicial interpretations and special statutes).
2. **“Prosecutable”**: interaction with Article 8 of Chapter IV (limitation periods).
3. **“Lighter punishment”**: comparison standard.
4. **“Legally effective judgment”**: assessment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 12 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetroactivityCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.RetroactivityCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

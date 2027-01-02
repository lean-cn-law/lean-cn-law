# Supplementary provisions: Criminal Law Art. 452 (effective date and repeal/retention of listed decisions)

[中文](../../../topics/criminal/criminal-supplementary-provisions.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SupplementaryProvisionsCrime.lean) · [Mapping](../../mapping/criminal/criminal-supplementary-provisions.md)

Article 452 of the Criminal Law provides: 本法自1997年10月1日起施行。列于本法附件一的全国人民代表大会常务委员会制定的条例、补充规定和决定，已纳入本法或者已不适用，自本法施行之日起，予以废止。列于本法附件二的全国人民代表大会常务委员会制定的补充规定和决定予以保留。其中，有关行政处罚和行政措施的规定继续有效；有关刑事责任的规定已纳入本法，自本法施行之日起，适用本法规定。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 452.
- Distinct from the existing modules; no duplication.
- Not covered: the effective-date sentence (October 1, 1997); the specific lists in Attachments 1 and 2; the assessment of “incorporated or no longer applicable”, “administrative penalties and measures” and “criminal liability”.

## Boundaries proved by the model

- **Article 452 para. 2 (repeal of Attachment 1 decisions)**: listed in Attachment 1 ∧ incorporated or no longer applicable → repealed from the effective date.
- **Article 452 para. 3 (retention of Attachment 2 decisions)**: listed in Attachment 2 → retained.
- **Article 452 para. 3 (administrative provisions remain valid)**: listed in Attachment 2 ∧ administrative penalty or measure provisions → remain valid.
- **Article 452 para. 3 (criminal provisions apply this Law)**: listed in Attachment 2 ∧ criminal liability provisions incorporated → this Law applies from the effective date.

## Examples and boundaries

- Conjunctive requirements in each paragraph: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **Specific lists of decisions in Attachments 1 and 2**: left to legal review.
2. **“Incorporated or no longer applicable”**: assessment.
3. **Division between “administrative penalties and measures” and “criminal liability”**: determined by the content of each decision.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 452 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryProvisionsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryProvisionsCrime.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

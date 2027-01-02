# Definition and exclusions of obscene articles: the three rules under Criminal Law Art. 367

[中文](../../../topics/criminal/criminal-pornography-definition.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PornographyDefinitionCrime.lean) · [Mapping](../../mapping/criminal/criminal-pornography-definition.md)

Article 367 of the Criminal Law provides: “obscene articles” means lewd books, films, video tapes, audio tapes, pictures and other obscene articles that specifically depict sexual conduct or blatantly promote pornography. Scientific works concerning human physiology or medical knowledge are not obscene articles. Literary or artistic works of artistic value that contain pornographic content are not deemed obscene articles.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 367.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “specifically depicts sexual conduct or blatantly promotes pornography”, “lewdness”, “human physiology or medical knowledge” and “artistic value”; the elements and penalties of Articles 363 to 366.

## Boundaries proved by the model

- **Article 367 para. 1 (definition)**: specifically depicts sexual conduct or blatantly promotes pornography ∧ lewd books, films, tapes, pictures or other obscene articles → obscene article.
- **Article 367 para. 2 (scientific works exclusion)**: concerns human physiology or medicine ∧ scientific work → not an obscene article.
- **Article 367 para. 3 (artistic works exclusion)**: literary or artistic work ∧ artistic value ∧ contains pornographic content → not deemed an obscene article.

## Examples and boundaries

- Para. 1 two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Para. 2 and para. 3 conjunctions work the same way.

## Questions for legal review

1. **“Specifically depicts sexual conduct or blatantly promotes pornography”**: the assessment standard.
2. **“Lewdness”**: the assessment standard.
3. **“Scientific works concerning human physiology or medical knowledge”**: scope.
4. **“Literary or artistic works of artistic value”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 367 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PornographyDefinitionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PornographyDefinitionCrime.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

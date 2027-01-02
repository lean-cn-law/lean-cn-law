# Rules to be observed during public surveillance: the five duties under Criminal Law Art. 39

[中文](../../../topics/criminal/criminal-public-surveillance-duties.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceDutiesCrime.lean) · [Mapping](../../mapping/criminal/criminal-public-surveillance-duties.md)

Article 39 of the Criminal Law provides: an offender sentenced to public surveillance shall, during execution, observe the following rules: (1) observe laws and administrative regulations and accept supervision; (2) without approval of the executing authority, not exercise the rights of freedom of speech, publication, assembly, association, procession and demonstration; (3) report his activities according to the rules of the executing authority; (4) observe the rules of the executing authority on visiting; (5) obtain approval of the executing authority before leaving the city or county of residence or changing residence. Offenders sentenced to public surveillance shall receive equal pay for equal work in labor.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 39.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “observe laws and administrative regulations and accept supervision”, “not exercise freedoms without approval”, “report activities”, “rules on visiting” and “obtain approval before leaving or changing residence”; equal pay for equal work (second sentence); the specific executing authority; consequences of violation and the Article 38 term.

## Boundaries proved by the model

- **Article 39 (five duties during public surveillance)**: simultaneously observes rules (1)–(5) → Article 39 requirement satisfied.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Executing authority”**: specific organ and powers.
2. **“Rules on visiting”**: content and scope.
3. **“Equal pay for equal work”**: implementation of the second sentence (not modeled).
4. **Consequences of violation**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 39 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceDutiesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceDutiesCrime.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

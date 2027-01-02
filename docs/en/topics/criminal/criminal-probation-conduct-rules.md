# Rules to be observed during probation: the four duties under Criminal Law Art. 75

[中文](../../../topics/criminal/criminal-probation-conduct-rules.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ProbationConductRulesCrime.lean) · [Mapping](../../mapping/criminal/criminal-probation-conduct-rules.md)

Article 75 of the Criminal Law provides: an offender placed on probation shall observe the following rules: (1) observe laws and administrative regulations and accept supervision; (2) report his activities according to the rules of the supervising authority; (3) observe the rules of the supervising authority on visiting; (4) obtain approval from the supervising authority before leaving the city or county of residence or changing residence.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 75.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “observe laws and administrative regulations and accept supervision”, “report activities according to the rules of the supervising authority”, “rules on visiting” and “obtain approval before leaving or changing residence”; consequences of violation (Article 77 para. 2 revocation).

## Boundaries proved by the model

- **Article 75 (probation conduct rules)**: simultaneously observes rules (1)–(4) → Article 75 requirement satisfied.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Supervising authority”**: scope.
2. **“Rules on visiting”**: content and scope.
3. **“Leaving the city or county of residence or changing residence”**: scope.
4. **Consequences of violation**: Article 77 para. 2 (not modeled).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 75 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationConductRulesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationConductRulesCrime.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

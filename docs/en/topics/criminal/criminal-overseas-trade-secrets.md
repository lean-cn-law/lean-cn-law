# Stealing, probing, buying or illegally providing trade secrets for overseas entities: Criminal Law Art. 219-1

[中文](../../../topics/criminal/criminal-overseas-trade-secrets.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/OverseasTradeSecretsCrime.lean) · [Mapping](../../mapping/criminal/criminal-overseas-trade-secrets.md)

Article 219-1 of the Criminal Law provides: 为境外的机构、组织、人员窃取、刺探、收买、非法提供商业秘密的，处五年以下有期徒刑，并处或者单处罚金；情节严重的，处五年以上有期徒刑，并处罚金。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 219-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “overseas institutions, organizations or personnel”, “stealing, probing, buying or illegally providing”, “trade secrets” and “serious circumstances”; sentencing discretion.

## Boundaries proved by the model

- **Article 219-1 (two penalty tiers)**: basic and serious tiers are exclusive.
- **Article 219-1 fixed-term bounds**: basic 6–60 months; aggravated 60–180 months.

## Examples and boundaries

- Month bounds: 5/6/60/61 for 6–60; 59/60/180/181 for 60–180.

## Questions for legal review

1. **“Overseas institutions, organizations or personnel”**: scope.
2. **“Stealing, probing, buying or illegally providing”**: forms of conduct.
3. **“Trade secrets”**: scope.
4. **“Serious circumstances”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 219-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OverseasTradeSecretsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.OverseasTradeSecretsCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

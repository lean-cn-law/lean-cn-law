# Refusing to pay labor remuneration: Criminal Law Art. 276-1

[中文](../../../topics/criminal/criminal-unpaid-labor-remuneration.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/UnpaidLaborRemunerationCrime.lean) · [Mapping](../../mapping/criminal/criminal-unpaid-labor-remuneration.md)

Article 276-1 of the Criminal Law provides: 以转移财产、逃匿等方法逃避支付劳动者的劳动报酬或者有能力支付而不支付劳动者的劳动报酬，数额较大，经政府有关部门责令支付仍不支付的，处三年以下有期徒刑或者拘役，并处或者单处罚金；造成严重后果的，处三年以上七年以下有期徒刑，并处罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。有前两款行为，尚未造成严重后果，在提起公诉前支付劳动者的劳动报酬，并依法承担相应赔偿责任的，可以减轻或者免除处罚。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 276-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “amount relatively large”, “ordered by the relevant government department”, “serious consequences” and “directly responsible persons in charge”; criminal detention; sentencing discretion.

## Boundaries proved by the model

- **Article 276-1 para. 1**: three-way elements; two exclusive penalty tiers; fixed-term bounds 6–36, 36–84 months.
- **Article 276-1 para. 2**: unit crime.
- **Article 276-1 para. 3**: four-way mitigation conjunction.

## Examples and boundaries

- Month bounds: 5/6/36/37 for 6–36; 35/36/84/85 for 36–84.

## Questions for legal review

1. **“Amount relatively large”**: the standard.
2. **“Ordered by the relevant government department”**: procedure and form.
3. **“Serious consequences”**: the assessment standard.
4. **“Directly responsible persons in charge and other directly responsible personnel”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 276-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnpaidLaborRemunerationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.UnpaidLaborRemunerationCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

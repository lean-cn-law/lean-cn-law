# Misappropriating entrusted property in breach of trust; illegally using funds: Criminal Law Art. 185-1

[中文](../../../topics/criminal/criminal-entrusted-property-misappropriation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/EntrustedPropertyMisappropriationCrime.lean) · [Mapping](../../mapping/criminal/criminal-entrusted-property-misappropriation.md)

Article 185-1 of the Criminal Law provides: 商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构，违背受托义务，擅自运用客户资金或者其他委托、信托的财产，情节严重的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金。社会保障基金管理机构、住房公积金管理机构等公众资金管理机构，以及保险公司、保险资产管理公司、证券投资基金管理公司，违反国家规定运用资金的，对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 185-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “breach of trustee duties”, “use without authorization”, “serious circumstances”, “especially serious circumstances”, “use of funds in violation of State regulations” and “directly responsible personnel in charge”; sentencing discretion; unit fine and criminal detention.

## Boundaries proved by the model

- **Article 185-1 para. 1**: three-way elements; two exclusive penalty tiers; fixed-term bounds 6–36, 36–120 months; fine bands 30,000–300,000, 50,000–500,000 yuan.
- **Article 185-1 para. 2**: two-way elements.

## Examples and boundaries

- Month bounds: 5/6/36/37 for 6–36; 35/36/120/121 for 36–120.
- Fine bounds: 29,999/30,000/300,000/300,001; 49,999/50,000/500,000/500,001.

## Questions for legal review

1. **“Breach of trustee duties” and “use without authorization”**: the assessment standard.
2. **“Serious” and “especially serious circumstances”**: the assessment standard.
3. **“Use of funds in violation of State regulations”**: scope.
4. **Interaction between unit fine and individual fine**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 185-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EntrustedPropertyMisappropriationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.EntrustedPropertyMisappropriationCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

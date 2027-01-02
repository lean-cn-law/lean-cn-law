# Fraudulently obtaining loans, bill acceptance or financial instruments: Criminal Law Art. 175-1

[中文](../../../topics/criminal/criminal-fraudulent-loans.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FraudulentLoansCrime.lean) · [Mapping](../../mapping/criminal/criminal-fraudulent-loans.md)

Article 175-1 of the Criminal Law provides: 以欺骗手段取得银行或者其他金融机构贷款、票据承兑、信用证、保函等，给银行或者其他金融机构造成重大损失的，处三年以下有期徒刑或者拘役，并处或者单处罚金；给银行或者其他金融机构造成特别重大损失或者有其他特别严重情节的，处三年以上七年以下有期徒刑，并处罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 175-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “deception”, “bank or other financial institution”, “especially major losses”, “other especially serious circumstances” and “directly responsible personnel in charge”; sentencing discretion; criminal detention.

## Boundaries proved by the model

- **Article 175-1 para. 1**: two-way elements; two exclusive penalty tiers; fixed-term bounds 6–36, 36–84 months.
- **Article 175-1 para. 2**: unit crime.

## Examples and boundaries

- Month bounds: 5/6/36/37 for 6–36; 35/36/84/85 for 36–84.

## Questions for legal review

1. **“Deception”**: the assessment standard.
2. **“Major loss”, “especially major loss”, “other especially serious circumstances”**: amount and circumstance standards.
3. **“Bank or other financial institution”**: scope.
4. **“Directly responsible persons in charge and other directly responsible personnel”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 175-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentLoansCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentLoansCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

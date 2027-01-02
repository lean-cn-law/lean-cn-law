# Concealing or intentionally destroying accounting vouchers, account books or financial reports: Criminal Law Art. 162-1

[中文](../../../topics/criminal/criminal-accounting-documents.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AccountingDocumentsCrime.lean) · [Mapping](../../mapping/criminal/criminal-accounting-documents.md)

Article 162-1 of the Criminal Law provides: 隐匿或者故意销毁依法应当保存的会计凭证、会计帐簿、财务会计报告，情节严重的，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 162-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “concealing or intentionally destroying”, “accounting vouchers, account books or financial reports required to be kept by law”, “serious circumstances” and “directly responsible personnel in charge”; sentencing discretion; criminal detention.

## Boundaries proved by the model

- **Article 162-1 para. 1**: two-way conjunction; fixed-term bounds 6–60 months; fine bounds 20,000–200,000 yuan.
- **Article 162-1 para. 2**: unit crime.

## Examples and boundaries

- Month bounds: 5/6/60/61; fine bounds: 19,999/20,000/200,000/200,001.

## Questions for legal review

1. **“Concealing or intentionally destroying”**: forms of conduct.
2. **“Serious circumstances”**: the assessment standard.
3. **“Accounting vouchers, account books or financial reports required to be kept by law”**: scope.
4. **“Directly responsible persons in charge and other directly responsible personnel”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 162-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AccountingDocumentsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.AccountingDocumentsCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

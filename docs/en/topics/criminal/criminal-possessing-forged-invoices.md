# Possessing forged invoices: Criminal Law Art. 210-1

[中文](../../../topics/criminal/criminal-possessing-forged-invoices.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PossessingForgedInvoicesCrime.lean) · [Mapping](../../mapping/criminal/criminal-possessing-forged-invoices.md)

Article 210-1 of the Criminal Law provides: 明知是伪造的发票而持有，数量较大的，处二年以下有期徒刑、拘役或者管制，并处罚金；数量巨大的，处二年以上七年以下有期徒刑，并处罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 210-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “knowingly possessing forged invoices”, “quantity relatively large”, “quantity huge” and “directly responsible personnel in charge”; sentencing discretion; criminal detention and public surveillance.

## Boundaries proved by the model

- **Article 210-1 para. 1**: two exclusive penalty tiers; fixed-term bounds 6–24, 24–84 months.
- **Article 210-1 para. 2**: unit crime.

## Examples and boundaries

- Month bounds: 5/6/24/25 for 6–24; 23/24/84/85 for 24–84.

## Questions for legal review

1. **“Knowingly possessing forged invoices”**: assessment of knowledge and possession.
2. **“Quantity relatively large” and “huge”**: amount standards.
3. **Scope of “invoices”**: interaction with invoice types in Article 209.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 210-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PossessingForgedInvoicesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.PossessingForgedInvoicesCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

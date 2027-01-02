# False bankruptcy: Criminal Law Art. 162-2

[中文](../../../topics/criminal/criminal-false-bankruptcy.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FalseBankruptcyCrime.lean) · [Mapping](../../mapping/criminal/criminal-false-bankruptcy.md)

Article 162-2 of the Criminal Law provides: 公司、企业通过隐匿财产、承担虚构的债务或者以其他方法转移、处分财产，实施虚假破产，严重损害债权人或者其他人利益的，对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 162-2; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “concealing property, assuming fictitious debts or other methods of transferring or disposing of property”, “false bankruptcy”, “seriously harming creditors or others” and “directly responsible persons in charge”; sentencing discretion; criminal detention.

## Boundaries proved by the model

- **Article 162-2 (elements)**: three-way conjunction.
- **Article 162-2 fixed-term bounds**: up to five years = 6–60 months.
- **Article 162-2 fine bounds**: 20,000–200,000 yuan.

## Examples and boundaries

- Three-way conjunction; month bounds 5/6/60/61; fine bounds 19,999/20,000/200,000/200,001.

## Questions for legal review

1. **“Other methods of transferring or disposing of property”**: scope.
2. **“Implementing false bankruptcy”**: assessment.
3. **“Seriously harming creditors or others”**: the assessment standard.
4. **“Directly responsible persons in charge and other directly responsible personnel”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 162-2 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseBankruptcyCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.FalseBankruptcyCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

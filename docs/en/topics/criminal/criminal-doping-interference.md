# Interfering with doping management: Criminal Law Art. 355-1

[中文](../../../topics/criminal/criminal-doping-interference.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DopingInterferenceCrime.lean) · [Mapping](../../mapping/criminal/criminal-doping-interference.md)

Article 355-1 of the Criminal Law provides: 引诱、教唆、欺骗运动员使用兴奋剂参加国内、国际重大体育竞赛，或者明知运动员参加上述竞赛而向其提供兴奋剂，情节严重的，处三年以下有期徒刑或者拘役，并处罚金。组织、强迫运动员使用兴奋剂参加国内、国际重大体育竞赛的，依照前款的规定从重处罚。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 355-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “doping”, “major domestic or international sports competitions”, “inducing, instigating or deceiving”, “knowingly”, “serious circumstances” and “organizing or forcing”; the extent of heavier punishment; criminal detention.

## Boundaries proved by the model

- **Article 355-1 para. 1 (elements)**: (inducing/instigating/deceiving ∨ knowingly providing doping) ∧ serious circumstances → elements established.
- **Article 355-1 para. 1 fixed-term bounds**: up to three years = 6–36 months.
- **Article 355-1 para. 2 (heavier punishment)**: organizes or forces an athlete to use doping in major competitions → punished more severely under para. 1.

## Examples and boundaries

- Disjunction ∧ serious circumstances; month bounds 5/6/36/37.

## Questions for legal review

1. **“Doping”**: catalogue and scope.
2. **“Major domestic or international sports competitions”**: scope.
3. **“Serious circumstances”**: the assessment standard.
4. **“Organizing or forcing” and extent of heavier punishment**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 355-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DopingInterferenceCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.DopingInterferenceCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

# Abuse of power in company and securities administration: elements and fixed-term bounds under Criminal Law Art. 403

[中文](../../../topics/criminal/criminal-company-securities-approval-abuse.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CompanySecuritiesApprovalAbuseCrime.lean) · [Mapping](../../mapping/criminal/criminal-company-securities-approval-abuse.md)

Article 403 of the Criminal Law has two paragraphs: paragraph 1 — personnel of state organs in the competent state departments who engage in favouritism and malpractice and abuse their power by approving or registering company establishment or registration applications, or stock or bond issuance or listing applications, that do not meet the conditions prescribed by law, causing major losses to public property, state and people's interests: up to five years or criminal detention. Paragraph 2 — where a superior department orders a registration authority and its personnel to carry out the act of the preceding paragraph, the directly responsible persons in charge are punished according to the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 403; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “personnel of state organs in the competent state departments”, “favouritism and malpractice”, “abuse of power”, “applications that do not meet the conditions prescribed by law”, “major losses to public property, state and people's interests”, “superior department” and “directly responsible persons in charge”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 403 para. 1 (elements)**: state organ personnel engage in favouritism and abuse of power ∧ approve or register ineligible applications ∧ cause major losses to public property, state and people's interests → elements established.
- **Article 403 para. 1 fixed-term bounds**: up to five years = 6–60 months.
- **Article 403 para. 2 (elements)**: superior department orders the registration authority and its personnel to carry out the para. 1 act ∧ directly responsible person in charge → punished according to the preceding paragraph.
- **Article 403 para. 2 fixed-term bounds**: punished according to the preceding paragraph (para. 1) = 6–60 months.

## Examples and boundaries

- Para. 1 three-way conjunction: any element negated → negated; an undetermined element → undetermined; all established → established.
- Para. 2 two-way conjunction: both the superior department's order to carry out the para. 1 act and the directly responsible status established → established; either negated → negated; an undetermined element → undetermined.
- Month bounds: 5 negated, 6 and 60 established, 61 negated.

## Questions for legal review

1. **“Personnel of state organs in the competent state departments”**: scope (securities regulation, company registration, etc.).
2. **“Applications that do not meet the conditions prescribed by law”**: types of applications and conditions.
3. **“Favouritism and malpractice” and “abuse of power”**: forms of conduct and their boundary.
4. **Para. 2 “superior department” and “directly responsible persons in charge”**: scope and assessment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 403 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CompanySecuritiesApprovalAbuseCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CompanySecuritiesApprovalAbuseCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

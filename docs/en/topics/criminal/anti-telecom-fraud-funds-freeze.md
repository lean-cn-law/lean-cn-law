# Fraud-related funds query, stop-payment, freezing, unfreezing and return system, and cooperation duty: Anti-Telecom Fraud Law Art. 20

[中文](../../../topics/criminal/anti-telecom-fraud-funds-freeze.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/FundsFreeze.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-funds-freeze.md)

Article 20 of the Anti-Telecom and Online Fraud Law provides: 国务院公安部门会同有关部门建立完善电信网络诈骗涉案资金即时查询、紧急止付、快速冻结、及时解冻和资金返还制度，明确有关条件、程序和救济措施。公安机关依法决定采取上述措施的，银行业金融机构、非银行支付机构应当予以配合。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of the listed funds measures system and “conditions, procedures and remedies”.

## Boundaries proved by the model

- **Article 20 para. 1**: public security with departments ∧ establishes funds measures system ∧ clarifies conditions/procedures/remedies.
- **Article 20 para. 2**: public security decides according to law ∧ bank/non-bank payment institution cooperates.

## Examples and boundaries

- Three-way and two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Emergency stop-payment, fast freezing, timely unfreezing”**: time limits and procedures.
2. **“Funds return”**: conditions and remedies.
3. **“Decides according to law”**: basis.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 20 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.FundsFreeze` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.FundsFreeze.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

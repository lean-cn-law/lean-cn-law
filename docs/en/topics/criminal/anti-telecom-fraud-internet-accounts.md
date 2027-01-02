# Re-verification of abnormal internet accounts and disposal of associated accounts: Anti-Telecom Fraud Law Art. 22

[中文](../../../topics/criminal/anti-telecom-fraud-internet-accounts.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/InternetAccounts.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-internet-accounts.md)

Article 22 of the Anti-Telecom and Online Fraud Law provides: 互联网服务提供者对监测识别的涉诈异常账号应当重新核验，根据国家有关规定采取限制功能、暂停服务等处置措施。互联网服务提供者应当根据公安机关、电信主管部门要求，对涉案电话卡、涉诈异常电话卡所关联注册的有关互联网账号进行核验，根据风险情况，采取限期改正、限制功能、暂停使用、关闭账号、禁止重新注册等处置措施。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “abnormal accounts”, “State regulations”, “public security/telecom authority request” and “associated internet accounts”.

## Boundaries proved by the model

- **Article 22 para. 1**: internet service provider ∧ abnormal accounts ∧ re-verifies ∧ takes disposal measures under State regulations.
- **Article 22 para. 2**: internet service provider ∧ on authority request ∧ verifies associated accounts ∧ risk-based measures.

## Examples and boundaries

- Four-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Suspected-fraud abnormal accounts”**: assessment.
2. **“Risk circumstances”**: classification.
3. **“Disposal measures”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 22 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetAccounts` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetAccounts.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

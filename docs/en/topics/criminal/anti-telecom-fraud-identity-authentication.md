# National network identity authentication public service and re-verification of abnormal accounts: Anti-Telecom Fraud Law Art. 33

[中文](../../../topics/criminal/anti-telecom-fraud-identity-authentication.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/IdentityAuthentication.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-identity-authentication.md)

Article 33 of the Anti-Telecom and Online Fraud Law provides: 国家推进网络身份认证公共服务建设，支持个人、企业自愿使用，电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者对存在涉诈异常的电话卡、银行账户、支付账户、互联网账号，可以通过国家网络身份认证公共服务对用户身份重新进行核验。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of public service, voluntary use and abnormal cards/accounts.

## Boundaries proved by the model

- **Article 33 sentence 1**: State promotes public service construction ∧ supports voluntary use.
- **Article 33 sentence 2**: listed operator/institution ∧ abnormal cards/accounts ∧ re-verifies via national service.

## Examples and boundaries

- Two-way and three-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“National network identity authentication public service”**: content.
2. **“Voluntary use”**: scope.
3. **“Re-verification”**: procedure.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 33 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.IdentityAuthentication` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.IdentityAuthentication.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

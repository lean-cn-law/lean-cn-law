# Operator publicity and warnings, media education and reporting: Anti-Telecom Fraud Law Art. 30

[中文](../../../topics/criminal/anti-telecom-fraud-publicity-reporting.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/PublicityReporting.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-publicity-reporting.md)

Article 30 of the Anti-Telecom and Online Fraud Law provides: 电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者应当对从业人员和用户开展反电信网络诈骗宣传，在有关业务活动中对防范电信网络诈骗作出提示，对本领域新出现的电信网络诈骗手段及时向用户作出提醒，对非法买卖、出租、出借本人有关卡、账户、账号等被用于电信网络诈骗的法律责任作出警示。新闻、广播、电视、文化、互联网信息服务等单位，应当面向社会有针对性地开展反电信网络诈骗宣传教育。任何单位和个人有权举报电信网络诈骗活动，有关部门应当依法及时处理，对提供有效信息的举报人依照规定给予奖励和保护。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of concepts in the five-, two- and four-way conjunctions.

## Boundaries proved by the model

- **Article 30 para. 1**: operator publicity, tips, new-means reminder and warnings (five-way).
- **Article 30 para. 2**: media education (two-way).
- **Article 30 para. 3**: reporting, handling, reward and protection (four-way).

## Examples and boundaries

- Each group is a conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Illegally buying, renting or lending cards, accounts, etc.”**: scope.
2. **“Effective information”**: assessment.
3. **“Reward and protection”**: standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 30 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicityReporting` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicityReporting.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

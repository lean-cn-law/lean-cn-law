# Countermeasure technology support, coordinated construction and notice/appeal: Anti-Telecom Fraud Law Art. 32

[中文](../../../topics/criminal/anti-telecom-fraud-countermeasure-tech.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/CountermeasureTech.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-countermeasure-tech.md)

Article 32 of the Anti-Telecom and Online Fraud Law provides: 国家支持电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者研究开发有关电信网络诈骗反制技术，用于监测识别、动态封堵和处置涉诈异常信息、活动。国务院公安部门、金融管理部门、电信主管部门和国家网信部门等应当统筹负责本行业领域反制技术措施建设，推进涉电信网络诈骗样本信息数据共享，加强涉诈用户信息交叉核验，建立有关涉诈异常信息、活动的监测识别、动态封堵和处置机制。依据本法第十一条、第十二条、第十八条、第二十二条和前款规定，对涉诈异常情形采取限制、暂停服务等处置措施的，应当告知处置原因、救济渠道及需要提交的资料等事项，被处置对象可以向作出决定或者采取措施的部门、单位提出申诉。作出决定的部门、单位应当建立完善申诉渠道，及时受理申诉并核查，核查通过的，应当即时解除有关措施。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of countermeasure technology, sample sharing, cross-verification and appeal channels.

## Boundaries proved by the model

- **Article 32 para. 1**: State supports countermeasure R&D ∧ used for monitoring, blocking and disposal.
- **Article 32 para. 2**: listed departments ∧ coordinated construction ∧ sample sharing ∧ cross-verification ∧ monitoring/blocking/disposal mechanism.
- **Article 32 para. 3**: takes measures ∧ informs reasons/remedies/materials ∧ appeal channel and verification ∧ lifting upon passing.

## Examples and boundaries

- Two-, five- and four-way conjunctions.

## Questions for legal review

1. **“Countermeasure technology”**: scope.
2. **“Cross-verification of suspected user information”**: methods.
3. **“Immediate lifting upon passing verification”**: procedure.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 32 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.CountermeasureTech` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.CountermeasureTech.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

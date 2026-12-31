# Prohibition of illegal card/account trading, credit restrictions and appeals: Anti-Telecom Fraud Law Art. 31

[中文](../../../topics/criminal/anti-telecom-fraud-card-account-restrictions.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/CardAccountRestrictions.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-card-account-restrictions.md)

Article 31 of the Anti-Telecom and Online Fraud Law provides: 任何单位和个人不得非法买卖、出租、出借电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等，不得提供实名核验帮助；不得假冒他人身份或者虚构代理关系开立上述卡、账户、账号等。对经设区的市级以上公安机关认定的实施前款行为的单位、个人和相关组织者，以及因从事电信网络诈骗活动或者关联犯罪受过刑事处罚的人员，可以按照国家有关规定记入信用记录，采取限制其有关卡、账户、账号等功能和停止非柜面业务、暂停新业务、限制入网等措施。对上述认定和措施有异议的，可以提出申诉，有关部门应当建立健全申诉渠道、信用修复和救济制度。具体办法由国务院公安部门会同有关主管部门规定。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the specific assessment of cards/accounts and appeal/remedy systems.

## Boundaries proved by the model

- **Article 31 para. 1**: any unit/individual ∧ disjunction of three prohibited acts.
- **Article 31 para. 2 sentence 1**: police identification ∧ para. 1 act or criminal punishment ∧ credit record and restrictions.
- **Article 31 para. 2 sentence 2**: objection ∧ appeal ∧ appeal channels, credit repair and remedies.

## Examples and boundaries

- Para. 1 is a disjunction; both sentences of para. 2 are conjunctions.

## Questions for legal review

1. **“Real-name verification help”**: scope.
2. **“Identification by prefecture-level or above public security”**: procedure.
3. **“Credit repair”**: conditions.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 31 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.CardAccountRestrictions` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.CardAccountRestrictions.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

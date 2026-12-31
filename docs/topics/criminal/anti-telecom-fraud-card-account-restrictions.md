# 禁止非法买卖出租出借卡账户账号、信用记录限制措施与申诉救济：反电信网络诈骗法第31条

[English](../../en/topics/criminal/anti-telecom-fraud-card-account-restrictions.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/CardAccountRestrictions.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-card-account-restrictions.md)

《反电信网络诈骗法》第31条规定：任何单位和个人不得非法买卖、出租、出借电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等，不得提供实名核验帮助；不得假冒他人身份或者虚构代理关系开立上述卡、账户、账号等。对经设区的市级以上公安机关认定的实施前款行为的单位、个人和相关组织者，以及因从事电信网络诈骗活动或者关联犯罪受过刑事处罚的人员，可以按照国家有关规定记入信用记录，采取限制其有关卡、账户、账号等功能和停止非柜面业务、暂停新业务、限制入网等措施。对上述认定和措施有异议的，可以提出申诉，有关部门应当建立健全申诉渠道、信用修复和救济制度。具体办法由国务院公安部门会同有关主管部门规定。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：各类卡、账户、账号及申诉救济制度的具体认定。

## 模型核到的边界

- **第31条第一款**：任何单位和个人 ∧ 三类禁止行为择一。
- **第31条第二款第一句**：公安认定 ∧ 实施前款行为或受刑事处罚 ∧ 信用记录与限制措施。
- **第31条第二款第二句**：异议 ∧ 申诉 ∧ 申诉渠道、信用修复和救济制度。

## 算例与边界

- 第一款择一；第二款两句合取。

## 待法学复核的问题

1. **“实名核验帮助”**：范围。
2. **“设区的市级以上公安机关认定”**：程序。
3. **“信用修复”**：条件。

## 范围与验证

- 模型证明的是第31条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.CardAccountRestrictions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.CardAccountRestrictions.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 涉诈异常互联网账号重新核验与关联账号处置：反电信网络诈骗法第22条

[English](../../en/topics/criminal/anti-telecom-fraud-internet-accounts.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/InternetAccounts.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-internet-accounts.md)

《反电信网络诈骗法》第22条规定：互联网服务提供者对监测识别的涉诈异常账号应当重新核验，根据国家有关规定采取限制功能、暂停服务等处置措施。互联网服务提供者应当根据公安机关、电信主管部门要求，对涉案电话卡、涉诈异常电话卡所关联注册的有关互联网账号进行核验，根据风险情况，采取限期改正、限制功能、暂停使用、关闭账号、禁止重新注册等处置措施。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“涉诈异常账号”“国家有关规定”“公安机关、电信主管部门要求”“关联注册的有关互联网账号”的认定。

## 模型核到的边界

- **第22条第一款**：互联网服务提供者 ∧ 监测识别的涉诈异常账号 ∧ 重新核验 ∧ 根据国家有关规定采取处置措施。
- **第22条第二款**：互联网服务提供者 ∧ 根据公安/电信主管部门要求 ∧ 对关联账号核验 ∧ 根据风险情况采取处置措施。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“涉诈异常账号”**：认定。
2. **“风险情况”**：分级。
3. **“处置措施”**：范围。

## 范围与验证

- 模型证明的是第22条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetAccounts`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetAccounts.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

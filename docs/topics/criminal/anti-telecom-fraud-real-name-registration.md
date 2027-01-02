# 电话用户真实身份信息登记与代理商实名制管理：反电信网络诈骗法第9条

[English](../../en/topics/criminal/anti-telecom-fraud-real-name-registration.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/RealNameRegistration.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-real-name-registration.md)

《反电信网络诈骗法》第9条规定：电信业务经营者应当依法全面落实电话用户真实身份信息登记制度。基础电信企业和移动通信转售企业应当承担对代理商落实电话用户实名制管理责任，在协议中明确代理商实名制登记的责任和有关违约处置措施。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“电信业务经营者”“电话用户真实身份信息登记制度”“基础电信企业和移动通信转售企业”“代理商”“违约处置措施”的认定。

## 模型核到的边界

- **第9条第一款**：电信业务经营者 ∧ 全面落实实名登记制度。
- **第9条第二款**：基础电信企业/移动通信转售企业 ∧ 代理商实名制管理责任 ∧ 协议明确责任与违约处置措施。

## 算例与边界

- 二要件、三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“电话用户真实身份信息登记制度”**：内容。
2. **“代理商”**：范围。
3. **“违约处置措施”**：形式。

## 范围与验证

- 模型证明的是第9条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.RealNameRegistration`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.RealNameRegistration.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

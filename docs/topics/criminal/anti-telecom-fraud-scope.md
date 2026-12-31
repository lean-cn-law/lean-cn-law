# 地域与主体适用范围：反电信网络诈骗法第3条

[English](../../en/topics/criminal/anti-telecom-fraud-scope.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Scope.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-scope.md)

《反电信网络诈骗法》第3条规定：打击治理在中华人民共和国境内实施的电信网络诈骗活动或者中华人民共和国公民在境外实施的电信网络诈骗活动，适用本法。境外的组织、个人针对中华人民共和国境内实施电信网络诈骗活动的，或者为他人针对境内实施电信网络诈骗活动提供产品、服务等帮助的，依照本法有关规定处理和追究责任。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“在中华人民共和国境内实施”“中华人民共和国公民在境外实施”“境外的组织、个人”“提供产品、服务等帮助”的认定。

## 模型核到的边界

- **第3条第一款**：境内实施 ∨ 公民境外实施 → 适用本法。
- **第3条第二款**：境外组织、个人 ∧ 针对境内或者为他人针对境内提供帮助。

## 算例与边界

- 第一款择一；第二款二要件合取。

## 待法学复核的问题

1. **“在中华人民共和国境内实施”**：认定。
2. **“中华人民共和国公民在境外实施”**：范围。
3. **“境外的组织、个人”**：认定。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

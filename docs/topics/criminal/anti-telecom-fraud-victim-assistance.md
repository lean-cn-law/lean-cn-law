# 预警劝阻系统、追赃挽损返还与被害人救助：反电信网络诈骗法第34条

[English](../../en/topics/criminal/anti-telecom-fraud-victim-assistance.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/VictimAssistance.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-victim-assistance.md)

《反电信网络诈骗法》第34条规定：公安机关应当会同金融、电信、网信部门组织银行业金融机构、非银行支付机构、电信业务经营者、互联网服务提供者等建立预警劝阻系统，对预警发现的潜在被害人，根据情况及时采取相应劝阻措施。对电信网络诈骗案件应当加强追赃挽损，完善涉案资金处置制度，及时返还被害人的合法财产。对遭受重大生活困难的被害人，符合国家有关救助条件的，有关方面依照规定给予救助。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：预警劝阻系统、追赃挽损、重大生活困难及救助条件等认定。

## 模型核到的边界

- **第34条第一句**：公安机关会同相关部门 ∧ 建立预警劝阻系统 ∧ 对潜在被害人及时劝阻。
- **第34条第二句**：加强追赃挽损 ∧ 完善资金处置制度 ∧ 及时返还合法财产。
- **第34条第三句**：重大生活困难 ∧ 符合救助条件 ∧ 有关方面依规救助。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“潜在被害人”**：认定。
2. **“涉案资金处置制度”**：内容。
3. **“国家有关救助条件”**：依据。

## 范围与验证

- 模型证明的是第34条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.VictimAssistance`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.VictimAssistance.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

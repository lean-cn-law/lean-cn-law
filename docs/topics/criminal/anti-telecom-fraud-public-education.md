# 反电信网络诈骗宣传教育与单位、个人防范义务：反电信网络诈骗法第8条

[English](../../en/topics/criminal/anti-telecom-fraud-public-education.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/PublicEducation.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-public-education.md)

《反电信网络诈骗法》第8条规定：各级人民政府和有关部门应当加强反电信网络诈骗宣传，普及相关法律和知识，提高公众对各类电信网络诈骗方式的防骗意识和识骗能力。教育行政、市场监管、民政等有关部门和村民委员会、居民委员会，应当结合电信网络诈骗受害群体的分布等特征，加强对老年人、青少年等群体的宣传教育，增强反电信网络诈骗宣传教育的针对性、精准性，开展反电信网络诈骗宣传教育进学校、进企业、进社区、进农村、进家庭等活动。各单位应当加强内部防范电信网络诈骗工作，对工作人员开展防范电信网络诈骗教育；个人应当加强电信网络诈骗防范意识。单位、个人应当协助、配合有关部门依照本法规定开展反电信网络诈骗工作。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：各项宣传教育与防范概念的具体认定。

## 模型核到的边界

- **第8条第一款**：政府宣传普及。
- **第8条第二款**：特定主体精准宣传教育。
- **第8条第三款第一句**：单位内部防范与教育。
- **第8条第三款第二句**：个人防范意识。
- **第8条第三款第三句**：单位、个人协助配合。

## 算例与边界

- 各款为合取结构：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“受害群体的分布等特征”**：认定。
2. **“反电信网络诈骗宣传教育的针对性、精准性”**：标准。
3. **“内部防范”**：要求。

## 范围与验证

- 模型证明的是第8条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicEducation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicEducation.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

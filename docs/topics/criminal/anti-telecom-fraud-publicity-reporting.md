# 经营者宣传警示、媒体宣传教育与举报处理：反电信网络诈骗法第30条

[English](../../en/topics/criminal/anti-telecom-fraud-publicity-reporting.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/PublicityReporting.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-publicity-reporting.md)

《反电信网络诈骗法》第30条规定：电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者应当对从业人员和用户开展反电信网络诈骗宣传，在有关业务活动中对防范电信网络诈骗作出提示，对本领域新出现的电信网络诈骗手段及时向用户作出提醒，对非法买卖、出租、出借本人有关卡、账户、账号等被用于电信网络诈骗的法律责任作出警示。新闻、广播、电视、文化、互联网信息服务等单位，应当面向社会有针对性地开展反电信网络诈骗宣传教育。任何单位和个人有权举报电信网络诈骗活动，有关部门应当依法及时处理，对提供有效信息的举报人依照规定给予奖励和保护。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：五要件、二要件、四要件中各项概念的认定。

## 模型核到的边界

- **第30条第一款**：经营者宣传、提示、提醒与警示五要件。
- **第30条第二款**：媒体单位宣传教育二要件。
- **第30条第三款**：举报处理奖励保护四要件。

## 算例与边界

- 各款为合取结构：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“非法买卖、出租、出借本人有关卡、账户、账号等”**：范围。
2. **“有效信息”**：认定。
3. **“奖励和保护”**：标准。

## 范围与验证

- 模型证明的是第30条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicityReporting`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicityReporting.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

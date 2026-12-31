## 《反电信网络诈骗法》第三十七条：国际执法司法合作与跨境诈骗打击

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：国务院公安部门等会同外交部门加强国际执法司法合作，与有关国家、地区、国际组织建立有效合作机制，通过开展国际警务合作等方式，提升在信息交流、调查取证、侦查抓捕、追赃挽损等方面的合作水平，有效打击遏制跨境电信网络诈骗活动。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.InternationalCooperation`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.InternationalCooperation`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第37条（国际执法司法合作） | 公安部门会同外交部门 ∧ 加强国际执法司法合作 ∧ 建立有效合作机制 ∧ 提升多领域合作水平 ∧ 有效打击遏制跨境诈骗 → 第37条要求成立。 | `art37_international_cooperation_iff`, `art37_international_cooperation_negated_iff`, `art37_international_cooperation_edges` |

**未纳入本模块。** “国际执法司法合作”“有效合作机制”“国际警务合作”“跨境电信网络诈骗活动”的认定，均由外部规范或事实核定。

**适用说明。** 第37条为五要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.InternationalCooperation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.InternationalCooperation.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第037条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-international-cooperation.json`](../../../data/semantic_coverage/anti-telecom-fraud-international-cooperation.json)。

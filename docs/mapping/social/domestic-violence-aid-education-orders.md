## 《反家庭暴力法》第十九、二十二、二十七、二十九、三十二条：法律援助、加害人教育、保护令条件措施与送达执行（专题批次）

[《中华人民共和国反家庭暴力法》](https://xxgk.jcgov.gov.cn/szfgzbm/jcsgaj/fdzdgknr_31177/fgwj_31187/202203/t20220321_1570738.shtml)（`cn_06_023`）于 2015-12-27 通过，依第38条自 2016-03-01 施行。本专题批次覆盖法律援助与诉讼费用缓减免（第19条两款）、加害人法治教育与心理辅导（第22条）、人身安全保护令三项条件（第27条）、四类措施（第29条）及送达执行分工（第32条），共 7 个模型。

模块 `CnLaw.Semantics.Social.DomesticViolence.AidEducationAndOrders`，命名空间同。与既有 `DomesticViolence.Handling`、`DomesticViolence.Liability`、`FamilyViolence.Protection`、`ProtectionOrders.FilingAndReview` 及在途第8–12条 PR 不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第19条第1款 | 法律援助机构 ∧ 家暴受害人 → 依法提供法律援助。 | `art19_paragraph1_iff`, `art19_paragraph1_negated_iff`, `art19_paragraph1_edges` |
| 第19条第2款 | 人民法院 ∧ 家暴受害人 → 依法缓收、减收或者免收诉讼费用。 | `art19_paragraph2_iff`, `art19_paragraph2_negated_iff`, `art19_paragraph2_edges` |
| 第22条（法治教育） | 工会共青团妇联残联居委会村委会等 ∧ 加害人 → 进行法治教育。 | `art22_legal_education_iff`, `art22_legal_education_negated_iff`, `art22_legal_education_edges` |
| 第22条（心理辅导） | 列举组织 ∧ 必要时 → 获授权进行心理辅导（授权不表示必须进行）。 | `art22_counseling_iff`, `art22_counseling_negated_iff`, `art22_counseling_edges` |
| 第27条 | 明确被申请人 ∧ 具体请求 ∧ 遭受家暴或面临现实危险 → 保护令三项条件成立。 | `art27_iff`, `art27_negated_iff`, `art27_edges` |
| 第29条 | 已作出保护令 → 列举前三类措施获授权，第四类其他措施须保护申请人人身安全；未作出保护令则措施授权不成立。 | `art29_iff`, `art29_negated_iff`, `art29_edges` |
| 第32条 | 保护令作出 → 送达申请人/被申请人/公安机关/居委会村委会等 ∧ 法院执行 ∧ 公安机关及居委会村委会等协助执行。 | `art32_iff`, `art32_negated_iff`, `art32_edges` |

**未纳入本批。** 第7至38条中未覆盖的第35–38条留待后续批次；第8–12条已有在途专题 PR，不重复；第20、21、23–26、28、30、31、33、34条已由既有模块覆盖。第22条心理辅导及第29条第四类“其他措施”的开放范围由外部事实或有权解释核定；本批不作为立法缺陷定性。

**适用说明。** 本批 7 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。

**验证。** `lake build CnLaw.Semantics.Social.DomesticViolence.AidEducationAndOrders`；`python scripts/check_semantics_conformance.py --base origin/main`；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/DomesticViolence/AidEducationAndOrders.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）；`python scripts/check_anti_false_negative.py --files CnLaw/Semantics/Social/DomesticViolence/AidEducationAndOrders.lean`（0 blocking）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_023/articles/第019、022、027、029、032条.md`；全国覆盖登记见 [`data/semantic_coverage/domestic-violence-aid-education-orders.json`](../../../data/semantic_coverage/domestic-violence-aid-education-orders.json)。

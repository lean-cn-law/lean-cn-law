## 《人民调解法》第三十三条：司法确认、强制执行申请与确认无效后的救济

[《中华人民共和国人民调解法》第三十三条](https://fgw.sh.gov.cn/cmsres/6c/6c41bbe31a934271a09e30984f4188ba/e75020c51dac6f453738d047d0120f01.pdf#page=6)（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation` · 命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第 1 款申请 | 来源、双方必要性判断、三十日内和共同申请。 | `art33_confirmation_application_iff`, `art33_confirmation_application_negated_iff`, `art33_confirmation_application_edges` |
| 第 1 款审查 | 前段条件、法院及时审查并依法确认效力。 | `art33_court_review_iff`, `art33_court_review_negated_iff`, `art33_court_review_edges` |
| 第 2 款 | 委员会调解、确认有效以及拒绝履行或未全部履行。 | `art33_enforcement_application_iff`, `art33_enforcement_application_negated_iff`, `art33_enforcement_application_edges` |
| 第 3 款 | 委员会调解、确认无效，无须发生拒绝履行。 | `art33_invalidity_remedies_iff`, `art33_invalidity_remedies_negated_iff`, `art33_invalidity_remedies_edges` |
| 第 2、3 款用语 | 有效与无效分别关联原款文字，尚未确认与证据待核仅为事实状态。 | `art33_finding_sources` |
| 第 2、3 款 | 同一时点的同一法院结论不能同时支持两类途径。 | `art33_routes_exclusive` |

每一步都先核实协议是否经人民调解委员会调解达成。私下和解缺少这一来源，本条不能单独提供申请或救济依据。其他程序的适用另查。

申请是双方的选择。核对已经提出的申请时，还要看双方是否认为有必要，是否在协议生效之日起三十日内共同向人民法院提出。日数以外部已核实的生效起点和普通经过日数为输入，不计算起算争议、顺延等特殊情形。本款所指法院审查的履行要求包括及时审查和依法确认效力。确认有效、确认无效均可满足效力判断这一项。

后续以同一协议的法院结论为准，不由申请日推定结论。法院依法确认有效且一方拒绝履行或未全部履行，对方可申请强制执行。确认无效时，可通过人民调解变更原协议或达成新协议，也可向法院起诉。这里只判断可用的途径，实际申请、执行与诉讼结果另查。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第033条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-judicial-confirmation.json`](../../../data/semantic_coverage/people-mediation-judicial-confirmation.json)。

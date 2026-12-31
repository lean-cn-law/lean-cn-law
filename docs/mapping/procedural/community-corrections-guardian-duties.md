## 《社区矫正法》第五十三条：未成年社区矫正对象监护人的监护责任

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：未成年社区矫正对象的监护人应当履行监护责任，承担抚养、管教等义务。监护人怠于履行监护职责的，社区矫正机构应当督促、教育其履行监护责任。监护人拒不履行监护职责的，通知有关部门依法作出处理。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.GuardianDuties`，命名空间 `CnLaw.Semantics.CommunityCorrections.GuardianDuties`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第53条第一款（监护责任） | 未成年社区矫正对象的监护人 ∧ 履行监护责任 ∧ 承担抚养、管教等义务 → 第53条第一款要求成立。 | `art53_guardian_duties_iff`, `art53_guardian_duties_negated_iff`, `art53_guardian_duties_edges` |
| 第53条第二款第一句（怠于履行） | 监护人怠于履行监护职责 ∧ 社区矫正机构督促、教育其履行监护责任 → 第53条第二款第一句要求成立。 | `art53_guardian_neglect_remedy_iff`, `art53_guardian_neglect_remedy_negated_iff`, `art53_guardian_neglect_remedy_edges` |
| 第53条第二款第二句（拒不履行） | 监护人拒不履行监护职责 ∧ 通知有关部门依法作出处理 → 第53条第二款第二句要求成立。 | `art53_guardian_refusal_handling_iff`, `art53_guardian_refusal_handling_negated_iff`, `art53_guardian_refusal_handling_edges` |

**未纳入本模块。** “监护责任”“抚养、管教等义务”“怠于履行”“督促、教育”“拒不履行”“有关部门依法作出处理”的认定，均由外部规范或事实核定。

**适用说明。** 第53条三组规则均为合取结构。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.GuardianDuties`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.GuardianDuties.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第053条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-guardian-duties.json`](../../../data/semantic_coverage/community-corrections-guardian-duties.json)。

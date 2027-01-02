## 《社区矫正法》第五十一条：死亡报告与通知

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正对象在社区矫正期间死亡的，其监护人、家庭成员应当及时向社区矫正机构报告。社区矫正机构应当及时通知社区矫正决定机关、所在地的人民检察院、公安机关。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.DeathReport`，命名空间 `CnLaw.Semantics.CommunityCorrections.DeathReport`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第51条第一句（死亡报告） | 在社区矫正期间死亡 ∧ 监护人、家庭成员及时向社区矫正机构报告 → 第51条第一句要求成立。 | `art51_death_report_iff`, `art51_death_report_negated_iff`, `art51_death_report_edges` |
| 第51条第二句（通知） | 在社区矫正期间死亡 ∧ 社区矫正机构及时通知决定机关、所在地人民检察院、公安机关 → 第51条第二句要求成立。 | `art51_death_notification_iff`, `art51_death_notification_negated_iff`, `art51_death_notification_edges` |

**未纳入本模块。** “在社区矫正期间死亡”“及时”“社区矫正决定机关、所在地的人民检察院、公安机关”的认定，均由外部规范或事实核定。

**适用说明。** 第51条两句均为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.DeathReport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.DeathReport.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第051条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-death-report.json`](../../../data/semantic_coverage/community-corrections-death-report.json)。

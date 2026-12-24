---

## 全国人民代表大会议事规则 · 第三十二条代表建议答复期限与再办理答复

[《全国人民代表大会议事规则》](https://flk.npc.gov.cn/)（施行日期 2021-03-12，现行有效文本 `cn_02_014`，核对日期 2026-12-15）。
模块 `CnLaw.Semantics.Constitutional.Organization.RulesReplyDeadline`，命名空间 `CnLaw.Semantics.RulesReplyDeadline`。关联[法学复核认领 #442](https://github.com/lean-cn-law/lean-cn-law/issues/442)。

| 条款 | 规则和证明范围 | 公开定理 |
|---|---|---|
| 第32条前句 | 首次交办答复的三个月通常期限与六个月至迟上限，按整数完整月数比较，不折算固定天数。三值输出区分“已完成按期答复”（成立）、“期限届满仍未答复”（否定）与“尚未答复但仍在期限内”（未定）；`elapsedMonths` 向下取整，“三个月零一天”记为三个月，是否严格逾期由外部按实际日期核定。 | `firstReply_normal_iff`、`firstReply_outerCap_iff`、`firstReply_normal_negated_iff`、`firstReply_outerCap_negated_iff`、`firstReply_boundaries` |
| 第32条后句 | 代表不满意并提出意见、经办事机构交办后，有关机关、组织或者其上级机关、组织负有再作研究办理并负责答复的义务。 | `secondReplyDuty_iff`、`secondReplyDuty_negated_iff` |
| 第32条后句 | 再答复期限缺位：类推六个月、类推三个月与不设明定期限的候选解释并列，均标 `unverified`；候选适用域限定为再办理义务成立，并使用第二次交办的独立经过月数（`secondElapsedMonths`、`secondReplied`），不复用首次答复的经过月数。 | `secondReply_candidates_hold_iff`、`secondReply_candidates_unverified`、`secondReplyCandidate_applies_iff`、`secondReply_candidates_unverified_and_disagree`、`secondReply_analogy_periods_diverge` |

**合成对照**　首次答复在完整月数 3 个月内通常期限成立，4 个月超过通常期限，6 个月仍在至迟上限内，7 个月超过至迟上限。未答复但仍在期限内（如 1 个月）时通常期限与至迟上限均保留未定；4 个月未答复时通常期限否定而至迟上限仍为未定；7 个月未答复时至迟上限否定。再次答复已发生且自第二次交办起已满 7 个完整月时，类推六个月候选与不设明定期限候选产生分歧；已满 4 个完整月时类推三个月与类推六个月候选产生分歧。

**待复核**　第32条后句只规定“并负责答复”，未明定起算点和答复期限。是否类推适用首次答复的三个月或六个月期限，或由其他规则另行补充，均待法学复核；所有候选解释均标 `unverified`，不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。防误报；不作为缺陷入库；待法学复核。

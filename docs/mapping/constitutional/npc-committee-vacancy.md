---

## 全国人民代表大会组织法 · 专门委员会闭会期间主任委员空缺的主持与补位

[《中华人民共和国全国人民代表大会组织法》](https://flk.npc.gov.cn/)（施行日期 2021-03-12，现行有效文本 `cn_02_006`，核对日期 2026-12-15）。
模块 `CnLaw.Semantics.Constitutional.Organization.CommitteeVacancy`，命名空间 `CnLaw.Semantics.CommitteeVacancy`。关联[法学复核认领 #442](https://github.com/lean-cn-law/lean-cn-law/issues/442)。

| 条款 | 规则和证明范围 | 公开定理 |
|---|---|---|
| 第34条第3款 | 大会期间主任委员、副主任委员、委员均由主席团提名并经大会表决；闭会期间常务委员会任免范围仅限副主任委员和委员。 | `plenaryElectable_iff`、`recessAppointable_iff`、`chair_open_in_recess` |
| 第34条第3款 | 闭会期间主任委员席位空缺时不存在本模型下的主任委员补位路径；大会期间补位须同时具备空缺事实、主席团在代表中提名与大会补选表决已通过（`plenaryVotePassed`）。补位成立只表示法定路径存在，不推定具体人选已经产生或就任；表决未通过时补位不能成立。 | `recess_no_fill`、`plenary_fill_iff`、`chairCanBeFilled_iff`、`chair_fill_undetermined_vacancy_priority`、`plenary_fill_negated_of_one_negated`、`chair_fill_established_requires_vote_passed`、`chair_fill_not_established_of_vote_not_passed`、`chair_fill_independent_of_presider_facts` |
| 第36条第1款 | 主任委员主持委员会会议和工作，副主任委员仅协助；副主任委员可到会不产生法定主持权。 | `authorizedPresider_iff`、`viceChair_does_not_authorize_presiding` |
| 第34条第3款、第36条第1款 | 闭会期间主任委员空缺时，第三十四条无补位路径且第三十六条法定主持权不成立；两项候选解释的适用域同为闭会且已核空缺，同一见证同时适用并分歧，大会期间或空缺未核时退出该域。 | `recess_vacancy_deadlock`、`vacancy_candidates_unverified_and_disagree` |

**合成对照**　主任委员席位在大会可经表决产生，在闭会期间则不在常务委员会任免范围内。闭会期间主任委员空缺时，即使副主任委员可到会、补选表决已通过，第三十四条未提供补位路径，第三十六条的法定主持权亦不成立。

**待复核**　第24条对常务委员会委员长缺位另设明文代理机制，第36条对专门委员会未作同类规定。已以 `Interpretation.Candidate` 并列记录严格文义与类推第24条/副主任委员临时主持两个候选解释，均标 `unverified`，不进入现行规则集；其性质属立法瑕疵、解释空白或有意留白，待法学复核，不擅自定性。防误报；不作为缺陷入库；待法学复核。

---

## 《境外非政府组织境内活动管理法》第17条：紧急临时活动备案期限（待法学复核）

[《中华人民共和国境外非政府组织境内活动管理法》](https://flk.npc.gov.cn/)（2017年11月4日修正，2017年11月5日起施行，`cn_06_025`，核对日期 2026-12-15）。
模块 `CnLaw.Semantics.Social.ForeignNGO.TemporaryActivityFiling`。关联[法学复核认领 #446](https://github.com/lean-cn-law/lean-cn-law/issues/446)。

| 条款 | 核验内容与结论 | 公开定理 |
| --- | --- | --- |
| 第9条第1款 | 未登记设立代表机构而开展临时活动的，应当依法备案。 | `temporaryFilingObligation_iff` |
| 第9条第2款 | 境外非政府组织未登记设立代表机构、开展临时活动未经备案的，不得在中国境内开展或者变相开展活动，不得委托、资助或者变相委托、资助中国境内任何单位和个人在中国境内开展活动；触发状态为两者同时成立。 | `unfiledProhibitionApplies_iff` |
| 第17条第1至2款 | 普通情形须在开展前十五日（含）向其所在地登记管理机关备案，并提交六项列明文件、材料；紧急情形备案时间不受提前十五日限制，但备案义务本身不解除。距开展日以整数天数表示（15为十五日前、0为当日、负数为开展后）。 | `filingTimeCompliant_iff`、`filingTimeCompliant_negated_iff`、`emergency_no_time_limit`、`temporaryFilingCompliant_iff`、`emergency_unfiled_tension` |
| 第17条第3款 | 临时活动期限不超过一年（整月数≤12）；确实需要延长的应重新备案，未延长或已重新备案为合规。 | `activityDurationValid_iff`、`extensionRefilingCompliant_iff` |
| 第17条第4款 | 在备案临时活动域内，登记管理机关认定备案活动不符合第5条即触发及时通知中方合作单位停止活动的义务；通知义务触发后再以已发出通知与通知及时检验履行合规。 | `stopMechanismTriggered_iff`、`stopMechanismCompliant_iff`、`filingExamples` |
| 第30条 | 以经备案的名称开展活动；活动结束后三十日内书面报送活动、资金情况；活动后报告不替代第17条备案。 | `approvedNameUsed_iff`、`postActivityReportCompliant_iff`、`report_does_not_replace_filing`、`relatedProvisionExamples` |
| 第32条 | 境内主体不得接受未登记代表机构、临时活动未经备案的境外非政府组织的委托、资助或代理。 | `chineseEntityAcceptanceProhibited_iff` |
| 第17条第2款候选解释 | 并列严格文义（仅免除提前十五日限制、文本未设补备案截止日）与尽快备案候选（活动结束后才补备案不满足时间要求）。仅在紧急、已备案且仅活动结束后备案时发生分歧。两候选均为 `unverified`，不进入现行规则集。 | `emergency_candidates_disagree_iff`、`emergencyCandidateExamples` |

**合成对照。** 普通情形第15日前备案成立、第14日否定；紧急情形开展当日或开展后100日提交均不受第17条时间限制，但未备案仍触发第9条第2款禁止且综合备案状态否定；活动后第30日报告成立、第31日否定，报告成立不能替代备案。期限12个月可过、13个月越界；延长未重新备案否定。备案活动经机关认定不符合第5条时，即使尚未发出通知或通知事实待定，通知义务仍触发；仅已发出且及时通知才履行合规。候选示例中，紧急且仅在活动结束后备案时，严格文义接受而尽快备案候选拒绝。

**待法学复核。** 第17条第2款紧急情形仅免提前十五日备案而未明确补备案期限、以及该空白属于立法瑕疵、解释空白还是有意留白，均待法学复核。模型不将线索 `720893a206ab` 作为缺陷入库；候选「尽快备案」不自行设定具体天数阈值。映射采用现行施行版本（2017年11月5日起施行）。未做独立 Norm 对照。

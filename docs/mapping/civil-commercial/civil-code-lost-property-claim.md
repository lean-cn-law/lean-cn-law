---

## 《中华人民共和国民法典》遗失物招领公告与一年归国家期间衔接

[《中华人民共和国民法典》](https://flk.npc.gov.cn/)（2020年5月28日通过，2021年1月1日起施行；全国骨架 `law_id` `cn_03_001`，核对日期 2026-12-15）。
模块 `CnLaw.Semantics.CivilCommercial.Property.LostPropertyClaim`，定理前缀 `CnLaw.Semantics.LostPropertyClaim`。关联[法学复核认领 #443](https://github.com/lean-cn-law/lean-cn-law/issues/443)。既有 `CnLaw.Semantics.LostPropertyAcquisition` 模块保留不动，本专题只新增本模块与对应分片。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第314条 | 拾得遗失物须返还权利人；及时通知权利人或送交公安等有关部门为择一义务，未通知且未送交即违反。 | `art314_iff`、`art314_noticeOrDelivery_iff` |
| 第315条 | 部门收到遗失物后，知道权利人的负及时通知领取义务，不知道的负及时发布招领公告义务；两分支互斥。知道并通知后不领取时未设公告义务。 | `art315_iff`、`art315_notifyBreach_iff`、`knownNonclaim_gap`、`voluntary_notice_cures_clock`、`lostPropertyCandidates_unverified`、`lostPropertyCandidates_disagree` |
| 第316条 | 送交前/领取前须妥善保管；因故意或重大过失致毁损灭失的承担民事责任。 | `art316_iff` |
| 第317条 | 领取时支付必要费用、有悬赏承诺时按承诺履行；拾得人侵占遗失物时两项请求权均被阻断。 | `art317_iff`、`art317_embezzlement_bars_claims` |
| 第318条 | 自发布招领公告之日起一年内无人认领归国家所有；按365日比较，第365日不归一、第366日期内无人认领归一，期内认领不归一，期满后认领仍归一；未发布公告时无起算点。 | `escheat_year_boundaries`、`escheat_no_notice`、`escheat_pending`、`escheat_examples` |

合成回归固定其他事实，分别改变拾得/返还、通知或送交、知道权利人、认领、公告发布与起算时点：知道权利人、已通知、不领取且未公告时，第315条公告义务为否定而 `knownNonclaimGap` 成立、第318条归国家效果为否定；若部门主动发布公告且满一年无人认领，则衔接标记消失、归国家效果成立；公告发布日未知保留待定。

“一年”按365日整数比较（公告日、通知领取日与查询日为相对日编号），闰年及自然月由外部核定；费用数额、悬赏有效性、侵占与遗失物实体认定均不由本模型判断，第319条参照规定未建模。三种候选解释（承认字面衔接空白、以通知领取日为类推起算点、主动公告可治愈）均登记为未核状态，不进入现行规则集；其中类推起算候选显式以通知领取日为参数，与字面口径在同一事实域上对一年期间届满后的衔接空白给出相反判断。知道权利人经通知不领取时招领公告与一年归国期间衔接的线索（`a75d8abe7b76`）**待法学复核**，不擅自认定 `legislativeDefect`/`interpretiveGap`/`constructiveLeave`。

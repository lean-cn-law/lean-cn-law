---

## 《中华人民共和国海上交通安全法》遇险人员拒绝救助与相应救助措施对象（解释假设）

[《中华人民共和国海上交通安全法》](https://flk.npc.gov.cn/)（2021年4月29日修订，2021年9月1日起施行；全国骨架 `law_id` `cn_04_005`，核对日期 2026-12-15，并经国家法律法规数据库官方现行文本复核第66、72、74、75、76条）。
模块 `CnLaw.Semantics.Administrative.MaritimeTraffic.RescueRefusal`，定理前缀 `CnLaw.Semantics.MaritimeTraffic.RescueRefusal`。关联[法学复核认领 #444](https://github.com/lean-cn-law/lean-cn-law/issues/444)。既有 `PortPassage` 模块保留不动，本专题只新增本模块与对应分片。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第66条 | 海上遇险人员依法享有获得生命救助的权利；生命救助优先于环境和财产救助。生命救助权按“人员+遇险”成立；生命救助与环境、财产救助需要并存时优先冲突成立，生命救助被后置即违反优先原则状态成立。 | `rescueRight_iff`、`art66_priority_iff` |
| 第72条 | 按官方全文分三款：遇险立即报告、禁止瞒报谎报；误发报警信号除立即报告外还应采取必要措施消除影响；其他任何单位、个人发现或获悉险情应立即报告。误发报警的消除影响义务本身及其违反状态均给出三态充要，并覆盖已报告仍未消除影响的回归情形。 | `art72Duty_iff`、`art72_reportBreach_iff`、`art72p2_iff`、`art72p3_iff`、`art72p2_eliminationDuty_three_state_iff`、`art72p2_eliminationBreach_three_state_iff`、`falseAlarm_reported_still_elimination` |
| 第74条第2款 | 船舶遇险时乘客服从船长指挥并配合应急措施；不服从即构成违反。 | `passengerObedience_iff` |
| 第75条 | 船舶、海上设施、航空器中任一主体收到求救信号或发现生命危险且不严重危及自身安全时，应尽力救助；未尽力即违反。纯人员、无三类主体时不成立义务或违反，主体身份未知保留待定。 | `art75Duty_iff`、`art75_breach_iff` |
| 第76条第1、2款 | 参加搜救者应服从现场指挥、报告动态；未经搜救中心同意不得擅自退出（分别见第1款第二句与第2款第二句）。参加搜救者义务本身、服从报告违反与擅自退出均给出三态充要。 | `art76_commandBreach_iff`、`art76_withdrawal_iff`、`art76_three_state_iff` |
| 第77条 | 第一款义务主体包括遇险船舶、海上设施、航空器与遇险人员。第二款原文为“遇险船舶、海上设施、航空器不配合救助的，现场指挥根据险情危急情况，可以采取相应救助措施”；本模型将“相应救助措施”暂记为措施授权、将“险情危急情况”暂按三值外部事实 `situationCritical` 处理，均属待法学复核的解释假设而非条文原词。对象匹配单独以三类列举对象的否定表达并与裁量条件分开：仅人员且无三类列举对象时对象不匹配标记成立；因身份可重叠，任一列举对象成立（即使人员同时成立）时标记否定；主体身份未知时标记待定。第一款义务、违反、第二款授权、对象不匹配、目的解释候选函数与两项候选成立状态均分别给出三态充要；违反条件分别锁定服从与及时接受救助，仅人员遇险、服从指令但未及时接受救助且三类载具均否时第一款违反成立而第二款授权不成立，接受救助未明时第一款违反未定。 | `art77_measureAuthorized_iff`、`art77_instructionDuty_three_state_iff`、`art77_instructionBreach_three_state_iff`、`art77_measureAuthorized_three_state_iff`、`art77_personOnlyGap_three_state_iff`、`art77_person_distress_refusal_regressions`、`art77_purposiveMeasureAuthorized_three_state_iff`、`art77_purposiveGap_three_state_iff`、`rescueCandidates_three_state_iff`、`personOnly_no_measured_authorization`、`ship_noncooperation_authorized`、`rescueExamples`、`rescueCandidates_unverified`、`rescueCandidates_disagree` |

合成回归固定其他事实，分别改变主体类别、不配合、危急程度、报告与救助履行、误发报警和生命/环境财产救助需要：人员作为唯一遇险对象且不配合、险情危急时，第二款措施授权为否定而对象不匹配标记 `personOnlyRemedyGap` 成立；把同一对象改为遇险船舶且危急程度否定时，授权不成立但列举对象存在使命中标记否定（不再以授权不成立代替对象未列举）；主体身份未知时标记待定。纯人员不满足第75条三类救助主体，未尽力不构成违反；船舶主体则违反成立。生命救助与环境、财产救助需要并存且生命救助被后置时优先违反状态成立。

全部要件以三值 `FactStatus` 表示，主体类别、遇险状态、服从/配合、危急程度、两项救助需要及“相应救助措施”等由外部核定，不用船籍替代事实类别。未判断“相应救助措施”的具体种类强度（“强制措施”仅为待复核的解释表述）、人身强制的合法边界、搜救费用、处罚赔偿及其他条款或国际条约。两项候选解释（严格按第二款列举的人员授权空白与目的解释下将人员纳入措施对象）均登记为未核状态，不进入现行规则集；后者以独立的目的解释函数判断对象空白是否消解，候选仅在险情危急等要件成立时与字面口径相反。第77条第二款未明确遇险人员拒绝救助时强制救助授权的线索（`e66aad885630`）**待法学复核**，不擅自认定 `legislativeDefect`/`interpretiveGap`/`constructiveLeave`。

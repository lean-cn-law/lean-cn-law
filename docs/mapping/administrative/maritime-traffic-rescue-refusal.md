---

## 《中华人民共和国海上交通安全法》遇险人员拒绝救助与强制措施对象

[《中华人民共和国海上交通安全法》](https://flk.npc.gov.cn/)（2021年4月29日修订，2021年9月1日起施行；全国骨架 `law_id` `cn_04_005`，核对日期 2026-12-15，并经 MCP 官方现行文本复核更新第66、72、74、75、76条）。
模块 `CnLaw.Semantics.Administrative.MaritimeTraffic.RescueRefusal`，定理前缀 `CnLaw.Semantics.MaritimeTraffic.RescueRefusal`。关联[法学复核认领 #444](https://github.com/lean-cn-law/lean-cn-law/issues/444)。既有 `PortPassage` 模块保留不动，本专题只新增本模块与对应分片。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第66条 | 海上遇险人员依法享有获得生命救助的权利；生命救助优先于环境和财产救助。生命救助权按“人员+遇险”成立；生命救助与环境、财产救助需要并存时优先冲突成立，生命救助被后置即违反优先原则状态成立。 | `rescueRight_iff`、`art66_priority_iff` |
| 第72条 | 按官方全文分三款：遇险立即报告、禁止瞒报谎报；误发报警信号除立即报告外还应采取必要措施消除影响；其他任何单位、个人发现或获悉险情应立即报告。 | `art72Duty_iff`、`art72_reportBreach_iff`、`art72p2_iff`、`art72p3_iff` |
| 第74条第2款 | 船舶遇险时乘客服从船长指挥并配合应急措施；不服从即构成违反。 | `passengerObedience_iff` |
| 第75条 | 收到求救信号或发现生命危险且不严重危及自身安全时，应尽力救助；未尽力即违反。 | `art75Duty_iff`、`art75_breach_iff` |
| 第76条第2、4款 | 参加搜救者应服从现场指挥、报告动态；未经搜救中心同意不得擅自退出。 | `art76_commandBreach_iff`、`art76_withdrawal_iff` |
| 第77条 | 第一款义务主体包括遇险船舶、海上设施、航空器与遇险人员；第二款强制措施授权仅涵盖船舶、海上设施、航空器，须具备不配合与险情危急。人员为唯一对象时措施授权不成立、衔接标记成立；对象为船舶时授权成立。 | `art77_measureAuthorized_iff`、`personOnly_no_measured_authorization`、`ship_noncooperation_authorized`、`rescueExamples`、`rescueCandidates_unverified`、`rescueCandidates_disagree` |

合成回归固定其他事实，分别改变主体类别、不配合、危急程度、报告与救助履行、误发报警和生命/环境财产救助需要：人员作为唯一遇险对象且不配合、险情危急时，第二款措施授权为否定而 `personOnlyRemedyGap` 成立；把同一对象改为遇险船舶则授权成立；生命救助与环境、财产救助需要并存且生命救助被后置时优先违反状态成立。

全部要件以三值 `FactStatus` 表示，主体类别、遇险状态、服从/配合、危急程度、两项救助需要及“相应救助措施”等由外部核定，不用船籍替代事实类别。未判断“相应救助措施”的具体种类强度、人身强制的合法边界、搜救费用、处罚赔偿及其他条款或国际条约。两项候选解释（严格按第二款列举的人员授权空白 vs. 目的解释下可对不配合人员采取必要措施）均登记为 `unverified`，不进入现行规则集。第77条第二款未明确遇险人员拒绝救助时强制救助授权的线索（`e66aad885630`）**待法学复核**，不擅自认定 `legislativeDefect`/`interpretiveGap`/`constructiveLeave`。

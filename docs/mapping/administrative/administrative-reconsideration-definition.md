---

## 行政复议法第2、19条：行政行为定义与复议适用范围

[《中华人民共和国行政复议法》](https://flk.npc.gov.cn/)（2023年修订，2024年1月1日施行，`cn_04_036`；核对日期 2026-12-15）。
模块 `CnLaw.Semantics.Administrative.Reconsideration.Definitions`，定理命名空间 `CnLaw.Semantics.ReconsiderationDefinitions`。
关联[法学复核认领 #444](https://github.com/lean-cn-law/lean-cn-law/issues/444)。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第2条第2款 | 字面命中包括行政机关的行为，以及法律、法规、规章授权组织在具备授权依据时的行为；受委托组织不在字面列举内，适用层面另列。 | `administrativeAct2Literal_iff`、`administrativeAct2_iff` |
| 第2条第1款 | 字面分支下本法适用须同时具备申请人资格、行政行为、认为合法权益受侵犯、提出申请及复议机关办理五项；“认为侵权”保留为外部事实。否定边界为任一构件明确不成立；未定边界为无构件明确不成立且五项不全成立。办理待核（行为肯定、申请等齐）恒为未定，不得改判否定。 | `scope2_iff`、`scope2_negated_iff`、`scope2_undetermined_iff`、`handlingPending_scope2_undetermined`、`handlingPending_scope2_not_negated` |
| 第2条第1、2款 | 并列比较“法律、法规、规章授权组织”封闭列举解释与“受委托组织等公共职能主体亦纳入”的扩张解释；二者均 `unverified`，不进入现行规则集，并在仅受委托组织作出行为的合成情形上结论相反。 | `art2Candidates_disagree_and_pending` |
| 第2条第2款、第19条第3款 | 仅受委托组织作出行为时，第2条第2款字面未命中，但适用层面及本法适用范围均保留未定而非直接否定；第19条第3款将委托机关确定为被申请人。 | `entrustedOnly_art2_pending_and_art19_respondent` |
| 第19条第1、3款 | 受委托组织作出行为的，被申请人为委托的行政机关；授权组织作为被申请人须同时具备授权依据。第19条输入与输出字段均为各款独立触发标记，可同时成立，不表示互斥的最终归属。第五个输出字段（机关、授权组织、委托机关、共同名义、承继机关）各给成立/否定/未定三态全称等式；第四、五位互换会使对应字段归属翻转，并由反例见证识破；第一位（复议申请）恒否时五个字段均被判为否定。 | `entrusted_respondent_iff`、`authorized_respondent_iff`、`respondent19_administrativeOrgan_iff`/`_negated_iff`/`_undetermined_iff`、`respondent19_authorizedOrganization_iff`/`_negated_iff`/`_undetermined_iff`、`respondent19_entrustingAdministrativeOrgan_iff`/`_negated_iff`/`_undetermined_iff`、`respondent19_jointAdministrativeOrgans_iff`/`_negated_iff`/`_undetermined_iff`、`respondent19_successorAdministrativeOrgan_iff`/`_negated_iff`/`_undetermined_iff`、`swapAuthEntrust_authorized_differs`、`swapAuthEntrust_entrusting_differs`、`allFields_negated_when_noApplication` |

建模边界：第2条第2款字面命中与法律适用分列：受委托组织情形不以字面否定直接作出确定否定，其归属依第19条第3款可能指向委托机关，具体适用保留未定。第19条输入与输出字段均为各款独立触发标记，可同时成立，非互斥的最终归属；机关撤销、职权变更后何者为被申请人，须结合具体承继事实另行核定。本专题聚焦《行政复议法》第2、19条文本，暂未纳入《行政复议法实施条例》第20–22条对授权、共同及未授权情形的对照，相关下位法衔接留待后续法学复核；亦暂未纳入《行政诉讼法》第2条第2款的对照，跨法定义衔接与适用边界留待后续法学复核。两项候选解释全部 `unverified`，不进入现行规则集，不擅自归入立法瑕疵、解释空白或有意留白。所有定理均为防误报核验、不作为缺陷入库、待法学复核；尚待独立 Norm 对照与法学复核。

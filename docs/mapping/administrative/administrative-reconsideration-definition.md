---

## 行政复议法第2、19条：行政行为定义与复议适用范围

[《中华人民共和国行政复议法》](https://flk.npc.gov.cn/)（2023年修订，2024年1月1日施行，`cn_04_036`；核对日期 2026-12-15）。
模块 `CnLaw.Semantics.Administrative.Reconsideration.Definitions`，定理命名空间 `CnLaw.Semantics.ReconsiderationDefinitions`。
关联[法学复核认领 #444](https://github.com/lean-cn-law/lean-cn-law/issues/444)。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第2条第2款 | 行政行为包括行政机关的行为，以及法律、法规、规章授权组织在具备授权依据时的行为。 | `administrativeAct2_iff` |
| 第2条第1款 | 本法适用须同时具备申请人资格、行政行为、认为合法权益受侵犯、提出申请及复议机关办理五项；“认为侵权”保留为外部事实。 | `scope2_iff` |
| 第2条第1、2款 | 并列比较“法律、法规、规章授权组织”封闭列举解释与“受委托组织等公共职能主体亦纳入”的扩张解释；二者均 `unverified`，不进入现行规则集，并在仅受委托组织作出行为的合成情形上结论相反。 | `art2Candidates_disagree_and_pending` |
| 第19条第1、3款 | 受委托组织作出行为的，被申请人为委托的行政机关；授权组织作为被申请人须同时具备授权依据。 | `entrusted_respondent_iff`、`authorized_respondent_iff` |

建模边界：本任务文本未含《行政诉讼法》第2条第2款原文，本模块不伪造跨法引文，也不直接判定两法行政行为定义是否分歧；跨法作用域边界留待法学复核。两项候选解释全部 `unverified`，不进入现行规则集，不擅自归入立法瑕疵、解释空白或有意留白。所有定理均为防误报核验、不作为缺陷入库、待法学复核；尚待独立 Norm 对照与法学复核。

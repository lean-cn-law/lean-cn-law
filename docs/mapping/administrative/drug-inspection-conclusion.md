---

## 药品管理法第98、100、121条：假劣药认定与检验结论载明

[《中华人民共和国药品管理法》](https://flk.npc.gov.cn/)（2019年8月26日修订，2019年12月1日施行，`cn_04_007`；核对日期 2026-12-15）。
模块 `CnLaw.Semantics.Administrative.DrugAdministration.InspectionConclusion`，定理命名空间 `CnLaw.Semantics.DrugAdministrationInspection`。
关联[法学复核认领 #444](https://github.com/lean-cn-law/lean-cn-law/issues/444)。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第98条 | 假药或劣药任一成立即满足定性，与生产、销售、使用行为分别合取；未取得批准证明文件生产进口须同时具备行为与未批准事实。第2、3款具体各项未在本任务骨架展开，保留为外部核定事实。 | `violations98_production_iff`、`violations98_unapproved_iff` |
| 第100条第1、2款 | 抽查检验程序合规须同时满足不得收取任何费用与抽样购买样品。 | `samplingDuty_iff` |
| 第121条 | 对假药、劣药的处罚决定触发载明质量检验结论义务；假劣药处罚决定成立而检验结论不可得时，全称义务下出现无法满足的载明状态。 | `duty121_iff`、`duty_without_conclusion` |
| 第121条 | 并列比较“全称适用于所有假劣药处罚决定”与“限缩为依法需要并已作出检验的情形”两项候选解释；二者均 `unverified`，不进入现行规则集，并在无需检验即可认定假劣药的合成情形上结论相反。 | `art121Candidates_disagree_and_pending` |

建模边界：任务提供的第98条骨架文本未展开第2、3款各项，模型不补造条文，仅将是否属于假药、劣药作为外部核定事实。第121条适用解释保留两项并列候选，全部 `unverified`，不进入现行规则集，不擅自归入立法瑕疵、解释空白或有意留白。所有定理均为防误报核验、不作为缺陷入库、待法学复核；尚待独立 Norm 对照与法学复核。

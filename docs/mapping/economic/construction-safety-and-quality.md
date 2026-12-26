## 建筑施工安全与工程质量：哪些条件必须先核实？

模块 `CnLaw.Semantics.Economic.Construction.SafetyAndQuality`，命名空间 `CnLaw.Semantics.Economic.Construction.SafetyAndQuality`。

《中华人民共和国建筑法》于 2019-04-23 第二次修正并施行（cn_05_029）。
本专题逐字核对仓库固定语料中第46至62条原文，落入既有权威目录 CnLaw/Semantics/Economic/Construction 合批建模。
第48条第二款鼓励企业为危险作业职工办理意外伤害保险，属倡导性规范，不设羁束义务模型；
第63条任何单位和个人对质量事故、质量缺陷有权检举、控告、投诉，属宣示性权利条款，不设另立模型。
第60条第一款关于合理使用寿命内地基基础与主体结构质量、第62条具体保修范围与最低保修期限由国务院规定，
均须外部认定后代入，本专题不臆造数值。未核事实保持待定，不编码为禁止。

| 条款 | 前提与边界 | 证明 |
| --- | --- | --- |
| 46 | 未经安全生产教育培训即上岗作业，命中第46条禁令；培训状态未核时禁令状态未定。 | `training_bar_iff`, `training_bar_negated_iff`, `training_bar_undetermined_iff` |
| 47 | 违章指挥或违章作业任一成立即触发第47条禁令，两者均否定才不触发。 | `violation_bar_iff`, `violation_bar_negated_iff`, `violation_bar_undetermined_iff`, `worker_rights_iff` |
| 48 | 依法参加工伤保险并缴纳工伤保险费两项同时成立，方为第48条第一款义务履行。 | `injury_compliance_iff` |
| 49 | 涉及主体或承重结构变动时，设计单位资格等级不足或设计方案明确缺失即禁止施工；等级足够且方案未核时禁止判定保持未定。 | `renovation_bar_iff`, `renovation_undetermined` |
| 50 | 房屋拆除须由具备安全条件的单位承担且由单位负责人对安全负责，两项同时成立方合规。 | `demolition_compliance_iff` |
| 51 | 施工中发生事故时，采取紧急措施与按国家有关规定及时报告两项均为羁束义务，缺一即未完全履行。 | `accident_response_iff` |
| 52 | 勘察、设计、施工质量符合国家安全标准且现行国家标准能适应安全要求，两项同时成立方为合规。 | `safety_conformity_iff` |
| 53 | 质量体系认证依自愿原则申请且认证合格，认证机构方颁发证书；未申请不得发证。 | `certification_iff` |
| 54 | 建设单位提出降低质量要求且设计、施工单位未予拒绝时，命中第54条禁止；建设单位未提出要求则不触发。 | `reduction_bar_iff` |
| 55 | 存在至少一个分包单位且分包工程质量责任成立时，总承包单位就该分包工程与分包单位承担连带责任。 | `joint_liability_iff`, `no_subcontract_no_joint` |
| 56 | 勘察设计文件须同时符合法律法规、质量安全标准、勘察设计规范与合同约定四项要求。 | `design_file_iff` |
| 57 | 建筑设计单位指定生产厂或供应商任一项即触发第57条禁令，与第25条发包人指定按主体分列。 | `designer_designation_iff` |
| 58 | 按设计图纸施工、不偷工减料、不擅自修改工程设计三项同时成立，方为第58条第二款施工合规。 | `construction_compliance_iff` |
| 59 | 建筑材料、构配件和设备须经检验且检验合格方可使用；合格但未检验仍不得使用。 | `material_gate_iff`, `uninspected_blocks`, `material_gate_negated_iff`, `material_gate_undetermined_iff` |
| 60 | 竣工时已发现渗漏、开裂等质量缺陷且未修复，触发第60条第二款修复义务违反。 | `repair_duty_iff` |
| 61 | 具备完整工程技术经济资料与经签署保修书、经竣工验收且验收合格，方可交付使用。 | `delivery_gate_iff`, `delivery_without_acceptance` |
| 62 | 质量缺陷落在保修范围内且自起算日起未超过国务院规定的最低保修期限时，保修义务成立。 | `warranty_duty_iff` |

条文引文与《建筑法》2019年修正版逐字一致。质量体系认证以自愿申请为前置条件；分包连带责任按实际分包单位数判断，
与总承包单位对整体工程的责任分列；第25条发包单位指定与第57条设计单位指定按主体相对性分别建模，不合并为单一全局谓词。

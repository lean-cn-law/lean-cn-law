## 外商投资法投资促进与管理基础（第5—14条）

《中华人民共和国外商投资法》 · cn_05_055 · 2020-01-01 施行 · 核对 2026-12-19

模块 CnLaw.Semantics.Economic.ForeignInvestment.PromotionAndManagement · 命名空间 CnLaw.Semantics.Economic.ForeignInvestment.PromotionAndManagement

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 5 | 国家依法保护外国投资者在中国境内的投资、收益和其他合法权益（保护义务/权利确认框架，恒等映射随外部核定；『其他合法权益』为开放列举，范围外保持未定）。 | `rightsProtectionDuty_identity`, `rightsProtectionDuty_undetermined` |
| 6 | 应当遵守中国法律法规（羁束义务）与不得危害国家安全、损害社会公共利益（禁止规范，以危害事实成立为触发、恒等映射不倒置）分列；守法义务合取两要件（negated 主导、fail-closed，危害未定时保持未定不臆断违法或合法）。 | `complianceDuty_identity`, `nationalSecurityHarmProhibited_identity`, `nationalSecurityHarmProhibited_trigger`, `lawfulInvestmentDuty_established_iff`, `lawfulInvestmentDuty_fail_closed`, `lawfulInvestmentDuty_harm_undetermined` |
| 7 | 国务院商务、投资主管部门与其他有关部门的职责（中央层级）与县级以上地方人民政府有关部门职责（地方层级）分列建模；术语相对性：层级与职责来源不同，不共享全局主管部门谓词。 | `centralAuthorityDuty_identity`, `localAuthorityDuty_identity` |
| 8 | 外商投资企业职工依法建立工会组织、开展工会活动的权利（权利确认）与企业应当为本企业工会提供必要活动条件的义务（羁束义务）分列对偶；权利≠义务，『必要的活动条件』开放概念不臆断。 | `unionRights_identity`, `unionConditionsDuty_identity` |
| 9 | 外商投资企业依法平等适用国家支持企业发展的各项政策（平等待遇权利，恒等映射随外部核定；政策范围为开放列举，范围外未定，不把平等适用编码为自动取得优惠）。 | `equalPolicyApplication_identity`, `equalPolicyApplication_undetermined` |
| 10 | 制定相关法规应当征求外商投资企业意见（羁束义务）与相关规范性文件、裁判文书等应当依法及时公布（羁束义务）分列；『适当方式』『及时』为需外部核定的开放概念，不臆断具体天数。 | `consultationDuty_identity`, `publicationDuty_identity` |
| 11 | 国家建立健全外商投资服务体系并提供法律法规、政策措施、投资项目信息等方面咨询和服务（服务义务框架，恒等映射随外部核定；『等方面』开放列举）。 | `serviceSystemDuty_identity`, `serviceSystemDuty_undetermined` |
| 12 | 国家与其他国家和地区、国际组织建立多边、双边投资促进合作机制（义务框架，恒等映射随外部核定；具体机制形式属范围外，不与具体条约义务混同）。 | `cooperationMechanismDuty_identity` |
| 13 | 『根据需要』设立特殊经济区域或实行试验性政策措施为裁量授权门控（非羁束义务）：需要事实 negated 则不触发（fail-closed）、undetermined 保持未定；两措施择一 or 主导（established 主导，皆 negated 才 negated）。 | `specialZoneOrPilotPolicy_established_iff`, `specialZoneOrPilotPolicy_or_dominates`, `specialZoneOrPilotPolicy_need_barred`, `specialZoneOrPilotPolicy_both_measures_negated` |
| 14 | 『鼓励和引导』在特定行业、领域、地区投资为倡导性政策（非义务，恒等映射）与『可以依照法律、行政法规或国务院规定享受优惠待遇』为裁量授权许可（以依法有规定为必要条件门控、fail-closed）分列；倡导≠优惠请求权。 | `encouragementGuidance_identity`, `preferentialTreatmentPermission_established_iff`, `preferentialTreatmentPermission_fail_closed` |

所引原文逐字核对仓库固定镜像 CnLawNational.N.Economic.S055（现行版施行日 2020-01-01，Layer-1 骨架 42 条 + Layer-2 霍菲尔德规范层 65 款/80 规范，s_5—s_14 对应 i_10—i_21），并与国家市场监督管理总局法规库（samr.gov.cn）2019-03-15 主席令全文逐字双向核对。2019-03-15 通过、2020-01-01 施行、《中外合资经营企业法》《外资企业法》《中外合作经营企业法》同时废止，第5—14条自制定以来未经修正、条号无位移。三层查重：远程 482 登记分片本法仅登记第4/20/25/26/28/34/35/36/42条，已合并专题覆盖第4/20/25/26/34/35/36/42条，在审 PR 2887 覆盖第15/16/21/22/23/39条，均不触及第5—14条。三值语义复用 Organization.FactStatus 强克莱尼：negated 主导 and、established 主导 or、not 保持 undetermined；范围外返回未定，不编码为禁止或义务否定。羁束义务（应当）与裁量授权（可以/根据需要）分列，禁止规范（第6条不得危害）以被禁止事实成立为触发、恒等映射不倒置，主体相对性（第7条中央/地方主管部门）分列，择一 or 主导（第13条），优惠待遇以依法有规定为必要条件门控 fail-closed。待外部核定：权益范围、危害事实、主管部门身份、政策范围、及时性、需要事实、优惠依据与授予。法大大睿契 MCP 本轮实测工具未检出（连续不可用），改用官方全文与镜像逐字语料；未使用任何案号识别工具。

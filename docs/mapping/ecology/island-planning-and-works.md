## 海岛规划报送、岸线工程与领海基点保护

[《中华人民共和国海岛保护法》](https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019567.shtml) · cn_07_016 · 2009-12-26 通过，2010-03-01 施行。所引原文与固定镜像一致（`lexifina/china-law@8cfb75cf/法律/海岛保护法`）。[2026-11-06 修改十五部法律的决定](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F)自公布之日起施行，未改动本专题所引条款。

模块 `CnLaw.Semantics.Ecology.IslandProtection.PlanningAndWorks` · 命名空间 `CnLaw.Semantics.IslandProtection.PlanningAndWorks`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 9.1–3 | 全国规划由国务院海洋主管部门组织编制，须会同本级有关部门、军事机关，报国务院审批；须确定分类保护原则、可利用无居民海岛与重点修复海岛等，并与全国城镇体系规划及全国土地利用总体规划衔接。 | `national_route`, `art9_plan_content_iff`, `art9_plan_alignment_iff` |
| 10.1 | 沿海省、自治区政府海洋主管部门牵头，同样须会同两方，报本级政府审批并报国务院备案。向国务院报批不能补足备案证据。 | `provincial_route` |
| 10.2–3 | 沿海直辖市的城市总体规划须纳入本行政区域海岛保护专项规划，专项规划还须规定分类保护的具体措施。 | `municipal_content` |
| 24.1–3 | 土地资源、水资源、能源状况均须调查评估。即使三项齐全且依法环评，是否超出环境容量未查明，综合结果仍未决；新建改建扩建项目须符合三项总量控制指标，开发建设须优先采用可再生能源及节水循环技术，并划定禁限开发区域、保护栖息地与生物多样性。 | `assessment_iff`, `capacity_pending`, `art24_total_control_iff`, `art24_green_tech_iff`, `art24_zoning_and_habitat_iff` |
| 25.1–2 | 生态保护设施可优先或同步建设。同步建设仍须先规划后建设。已先规划且设施未优先建设时，同步与否不明则顺序合规待核；工程造成生态破坏须负责修复并承担费用，无力修复时由县级以上政府责令停建并可指定部门组织修复。 | `sequence_iff`, `simultaneous_still_needs_plan`, `sequenceCheck_status`, `art25_restoration_iff` |
| 26.1–2 | 严格限制在有居民海岛沙滩建造建筑物、设施及采挖海砂，确需进行的须依法执行；沙滩上未经依法批准建造且造成法定严重生态破坏的触发拆除义务，缺少批准证据不能当作未经批准。 | `demolition_iff`, `art26_beach_building_iff`, `art26_beach_sand_iff` |
| 16.1–2、27.1 | 国务院和沿海地方政府保护自然资源、自然景观及历史人文遗迹；自然保护区内海岛禁止改变海岸线，禁止采挖破坏珊瑚及砍伐红树林。有居民海岛改变岸线或填海连岛受严格限制，其他改变岸线行为即使未命中明列报批路径仍受限制。 | `art16_general_protection_iff`, `art16_coral_mangrove_ban_iff`, `reserve_ban_iff`, `other_coast_change`, `strictRestriction_status` |
| 27.1–2 | 确需填海、围海改变岸线或确需填海连岛，查申请人提交项目论证报告、经批准的环评报告、其余应交文件及依法报经批准；即使手续记录齐全，保护区禁令仍独立适用。本法施行前建成的填海连岛工程造成严重生态破坏的，由省级海洋主管部门会同有关部门制定修复方案并报省级政府批准实施。 | `application_iff`, `paperwork_iff`, `approval_does_not_displace_ban`, `art27_pre_law_restoration_iff` |
| 37.1–5 | 基点所在省级政府划界并报国务院海洋主管部门备案，周边设置明显标志，禁止损毁擅移标志；县级以上海洋主管部门按国家规定实施监视监测；任何单位和个人负保护义务及发现破坏后及时报告义务。范围内工程无需另证地形地貌风险，其他活动须可能改变地形、地貌。 | `delineation_iff`, `zone_scope_iff`, `nonwork_risk`, `art37_markers_and_monitoring_iff`, `art37_public_protection_and_report_iff` |
| 37.2 | 例外限确需的基点保护工程，须科学论证、国务院海洋主管部门同意、同意后依法办理审批。划界备案不能代替同意。工程记录否定同意却肯定同意后已办手续时，两项输出均未决。 | `exception_iff`, `inconsistent_consent`, `consent_alone_insufficient`, `filing_cannot_replace_consent` |

每次核对同一规划或项目。第24至27条在此限有居民海岛。机关身份、区位、必要性、损害及手续记录均须外部核实。其他事实不足以决定结果时，未知项保留未决。不凭备案推定项目位置，不判断批准效力、处罚、规划依据或项目总量控制指标。

本模块已接入逐条原文—规则机器核验（NormVerify）：第 9、10、16、24、25、26、27 条整条完全核验通过；第 37 条中第 4 款因独立规范抽取快照遗漏法定限定语“按照国家规定”，保持未投影原文字面映射（100% 原文覆盖、如实部分核验）。法学复核仍待开展，多项条件同时适用不构成立法缺陷的证明。

---

## 土地管理法 · 国土空间规划、年度计划与耕地保护锚点

[《中华人民共和国土地管理法》](https://flk.npc.gov.cn/)（2019-08-26 修正，2020-01-01 施行，现行有效，`cn_07_006`，核对日期 2026-12-15）。条文已按协调者依据 MCP 现行官方文本更新的内容逐字复核；本模块版别绑定沿用 2020-01-01，MCP 现行版信息留待协调者统一处理。模块 `CnLaw.Semantics.Ecology.LandManagement.PlanningAnchors`，命名空间 `CnLaw.Semantics.LandManagement`。关联[生态环境法法学复核认领 #447](https://github.com/lean-cn-law/lean-cn-law/issues/447)。

| 条款 | 规则和证明范围 | 公开定理 |
| --- | --- | --- |
| 第4条 | 使用土地的单位或个人须严格按土地利用总体规划确定用途使用土地；未按用途使用且主体成立时触发违反。 | `landUseBreach_iff` |
| 第16条 | 下级规划建设用地总量不得超过上级控制指标，耕地保有量不得低于上级控制指标；两端边界均含相等。省级规划须确保本行政区域内耕地总量不减少。 | `hierarchyCompliant_iff`、`hierarchyBoundary`、`provinceTotalMaintained_iff` |
| 第18条 | 国土空间规划体系与编制要求五项标准保留为外部事实；经依法批准的国土空间规划是各类开发、保护、建设活动的基本依据，依法批准时开发、保护、建设三类活动均须以之为基本依据；已经编制国土空间规划是停止编制土地利用总体规划和城乡规划的共同事实条件，未确定时两项效果均为未定。 | `approvedSpatialPlanBasisMet_iff`、`spatialPlanningCessation_iff`、`spatialPlanningRequirements_iff`、`spatialPlanningUnknown` |
| 第20条 | 省会/自治区首府市、人口一百万以上城市、国务院指定城市并列且人口门槛含本数；规划一经批准必须严格执行，已批准而未严格执行触发违反。 | `cityPlanToStateCouncil_iff`、`cityPlanPopulationBoundary`、`executionBreach_iff` |
| 第21、22条 | 城市总体规划、村庄和集镇规划须与土规衔接且建设用地规模不得超过土规确定规模；江河湖泊规划须与土规衔接，管理保护范围和蓄洪滞洪区内土地利用须符合该规划及行洪、蓄洪、输水要求。 | `limitsRespected_iff`、`waterPlanConforms_iff` |
| 第23条 | 各级政府加强计划管理并控制建设用地总量；年度计划四项编制依据（国民经济和社会发展计划、国家产业政策、土地利用总体规划、建设用地和土地利用实际状况）须全部成立；须合理安排第63条集体经营性建设用地，编制审批程序与土规相同，审批下达后未严格执行另触发。 | `managementCompliant_iff`、`annualPlanBases_iff`、`annualPlanBases_blocked`、`annualPlanDuties_spec` |
| 第18、23、32、63条衔接 | 构造已编制国土空间规划且无有效旧土规的场景。字面读法下年度计划依据、省级执行对象及集体经营性建设用地规划前提缺失；并列字面、功能承接、旧土规过渡继续、另行衔接规则四项候选解释，均 `unverified`，不进入现行规则集。 | `literalAnchorGap_iff`、`literalAnchorGap_scenario`、`anchorCandidates_status`、`anchorCandidates_not_current`、`literal_functional_sameCase_disagree`、`legacy_bridging_sameCase_disagree`、`annualPlanBasis_noMasterPlan`、`provincialDuty_noMasterPlan`、`collectiveOperating_noMasterPlan` |
| 第24、25条 | 省级政府须将年度计划执行情况纳入国民经济和社会发展计划执行情况内容并向同级人大报告；改变土规确定用途未经批准触发违反；基础设施改变土规的国务院路径与省级权限内路径并列。 | `reportCompliant_iff`、`unauthorizedUseChange_iff`、`infrastructureModificationBasis_iff` |
| 第28条 | 统计机构和自然资源主管部门共同发布的土地面积统计资料是编制土规依据；须共同发布并作为规划依据使用。 | `statisticsBasisMet_iff` |
| 第30条 | 国家保护耕地、严格控制耕地转非耕地；国家实行占用耕地补偿制度，经批准占用耕地的，占用单位应落实数量质量相当的开垦或依法缴纳专款等补偿措施；经批准占用耕地按“占多少，垦多少”开垦数量相等、质量相当的耕地，无开垦条件或开垦不符合要求触发缴费路径；省级政府制定计划、监督或组织开垦并验收。 | `conversionControlMet_iff`、`compensationRegimeMet_iff`、`reclamationModel_spec`、`provincePlanDutyMet_iff` |
| 第32条 | 省级政府严格执行土规和年度计划、采取措施、确保总量不减少质量不降低；总量减少与质量降低分别触发国务院责令开垦、整治，新开垦和整治耕地须两部门验收；后备资源匮乏的报批减免及易地开垦须三项前置、国务院批准与数量质量相当。 | `provincialDutySatisfied_iff`、`provincialDuty_blocked`、`repairModel_spec`、`scarcityRelief_spec` |
| 第33、34、35条 | 国家实行永久基本农田保护制度，第33条第1款第（一）至（五）项五类耕地并列，列入者应根据土地利用总体规划划为永久基本农田并实行严格保护；永久基本农田比例按适用比例交叉相乘，未另定具体比例时采用一般标准百分之八十，分母为零保留未定；划定以乡镇为单位、县级两部门组织实施、落实到地块、纳入国家数据库，乡镇公告并设标志；划定后不得擅自占用改变用途，重点建设项目确难避让且涉及转用或征收须国务院批准，禁止调整县级、乡镇土规规避审批。 | `listedBasicFarmlandCategory_iff`、`basicFarmlandScopeMet_iff`、`ratioCompliant_iff`、`ratioDefault_iff`、`ratioBoundary`、`designationComplete_iff`、`basicFarmlandProject_spec` |
| 第62、63条 | 第62条第3款：农村村民建住宅须符合乡镇土规和村庄规划、不得占用永久基本农田，并尽量使用原有宅基地和村内空闲地；第63条第1款：集体经营性建设用地须由土规、城乡规划确定为经营性用途并依法登记，土地所有权人可以通过出让、出租等方式交由单位或者个人使用，并应签订书面合同，载明土地界址、面积、动工期限、使用期限、土地用途、规划条件和双方其他权利义务。 | `homesteadPlanViolation_iff`、`collectiveOperatingStatus_spec` |

**合成回归**　建设用地总量恰好等于上级控制指标、耕地保有量恰好等于下级控制指标均在上限/下限内，越界一项即不满足。人口正好 1,000,000 落入报国务院批准范围，999,999 不落入但省会城市仍落入。永久基本农田 4/5 等于一般标准 80% 满足，3/5 不满足，分母为零未定。第18条场景（已编制国土空间规划、无有效土规、未编制旧土规、无衔接规则）下字面解释与功能承接解释结论相反；旧土规过渡解释与另行衔接规则解释在同一域也产生分歧。全部候选状态由定理固定为 `unverified` 且不属于现行规则集。

**待法学复核**　全国语义审计线索 `d409fb916430` 涉及第18、23、32条（并见第63条）。本模块证明各候选解释的同案分歧，但不把第18条停止编制土规、城乡规划后第23、32、63条仍以土规为参照定性地为 `legislativeDefect`；候选解释均 `unverified`，是否属于解释空白、衔接规则待补或有意留白须法学复核。第17条列举项在任务法源文本中未展开，本模块不建模；第33条第1款所列五类耕地已按更新后的官方文本建模为并列列举，具体类别归属与“严格保护”程度仍由外部核定。“合理”“实际状况”“采取措施”“尽量”等开放概念均保留外部事实，不设阈值。金额与期间未涉及，面积比例用精确自然数交叉相乘。所有定理为防误报回归，不作为缺陷入库，尚待独立 Norm 对照及法学复核。

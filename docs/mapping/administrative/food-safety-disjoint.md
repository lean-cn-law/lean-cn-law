## 中华人民共和国食品安全法互斥条款实质规则建模（补齐 132 条未认领条款）

[《中华人民共和国食品安全法》](http://www.npc.gov.cn/npc/c2/c30834/202509/t20250912_447764.html)（2025 年 9 月 12 日第十四届全国人民代表大会常务委员会第十七次会议第三次修正，自 2025 年 12 月 1 日起施行，全国目录 `cn_04_052`）。全部 249 处法源引文逐字核对自固定镜像 `lexifina/china-law@8cfb75cfc5/法律/食品安全法` 与 2025 年修正决定，零异文。本专题新增 6 个独立模块覆盖全部 132 条未建模且未在开放 PR 中认领的条款，严格避开主分支既有 [`food-safety-control.md`](food-safety-control.md)（第 35、63、87、88、103–105、148 条）及开放 PR 占用的 14 条（第 41、122–126、128、130–136 条），保持条款与文件双重互斥。

### 一、总则、食品安全风险监测评估与食品安全标准（第 1–32 条）

模块：`CnLaw.Semantics.Administrative.FoodSafetyDisjoint.GeneralAndRiskStandards`

| 条款 | 改变结论的关键事实与边界 | 公开证明 |
| --- | --- | --- |
| 第 1–4 条 | 第 2 条核定中国境内六类受调整活动，并对食用农产品建立“原则遵守农产品质量安全法，但市场销售、有关质量安全标准制定、安全信息公布与农业投入品四类留归本法”的严格互补双输出；第 1、3、4 条分别刻画三重立法宗旨、四项工作原则与生产经营者安全主体责任。 | `art1_purpose_iff` `art2_scope_iff` `art3_principles_iff` `art4_operator_duty_iff` |
| 第 5–8 条 | 第 5 条区分国务院食安委、食安监管、卫生行政（制定公布国标须会同食安监管）及其他部门职权；第 6 条分列县级以上地方政府统筹机制与县级食安监管部门乡镇/特定区域派出机构；第 7–8 条核验分级评议考核与规划预算保障及部门配合。 | `art5_central_division_iff` `art6_local_governance_iff` `art7_accountability_iff` `art8_budget_and_coord_iff` |
| 第 9–13 条 | 第 9 条区分行业协会自律规范与消费者组织社会监督；第 10 条锁定新闻媒体报道真实、公正双硬性标准；第 11–13 条刻画科研与农药减毒淘汰、任何组织个人举报知情建议权及突出贡献表彰奖励。 | `art9_association_iff` `art10_education_media_iff` `art11_research_pesticide_iff` `art12_public_rights_iff` `art13_reward_iff` |
| 第 14–16 条 | 第 14 条分轨核验国家风险监测计划、风险信息核实通报、必要调整与省级备案；第 15 条核验技术机构数据真实报送及采样须按市场价付费；第 16 条核验隐患监测卫生部门三重通报报告与食安部门进一步调查。 | `art14_risk_monitoring_iff` `art15_monitoring_agency_iff` `art16_hazard_alert_iff` |
| 第 17–20 条 | 第 17 条锁定专家委员会评估、农兽药评估专家参加、严禁向生产经营者收费与市场价购样；第 18 条六项强制评估触发任一即成立；第 19 条部委建议直接调用第 18 条模型驱动卫生部门及时评估通报；第 20 条分省级以上监测互通与国务院级评估互通。 | `art17_risk_assessment_iff` `art18_assessment_trigger_iff` `art19_ministry_proposal_iff` `art20_health_agri_exchange_iff` |
| 第 21–23 条 | 第 21 条在评估得出不安全结论时强制触发立即公告停用、停止生产经营及必要时立即联合制修订国标；第 22–23 条刻画高风险综合分析警示公布与四原则多方风险交流。 | `art21_unsafe_conclusion_iff` `art22_risk_warning_iff` `art23_risk_communication_iff` |
| 第 24–28 条 | 第 25 条确立食品安全标准强制执行且排斥制定其他食品强制性标准；第 26 条全量覆盖八项法定标准内容；第 27 条严格分轨一般国标（卫生+食安+标委编号）、农兽药残留（卫生+农业+食安）与畜禽屠宰规程（农业+卫生）；第 28 条核验科学依据、公开征求意见与审评委员会审查通过。 | `art24_standard_purpose_iff` `art25_mandatory_exclusivity_iff` `art26_standard_content_iff` `art27_national_standard_iff` `art28_standard_procedure_iff` |
| 第 29–32 条 | 第 29 条限定仅地方特色食品且无国标时省级卫生部门可制地标并报备，且国标出台即行废止；第 30 条限定企业标准须严于国标/地标、本企业适用并报省级备案；第 31–32 条核验省级网站免费查阅下载及跟踪评价与企业行业协会发现问题立即报告。 | `art29_local_standard_iff` `art30_enterprise_standard_iff` `art31_standard_publication_iff` `art32_standard_evaluation_iff` |

### 二、食品生产经营一般规定与过程控制（第 33–34、36–40、42–62 条）

模块：`CnLaw.Semantics.Administrative.FoodSafetyDisjoint.ProductionAndProcessControl`

| 条款 | 改变结论的关键事实与边界 | 公开证明 |
| --- | --- | --- |
| 第 33–34、36 条 | 第 33 条双轨核验食品生产经营者十一项基本条件与非食品生产经营者贮存运输装卸适用第 6 项；第 34 条十三项绝对禁止行为任一即触发禁令；第 36 条核验小作坊和食品摊贩安全底线与省级管理办法。 | `art33_operation_conditions_iff` `art34_prohibited_foods_iff` `art36_small_workshop_vendor_iff` |
| 第 37–40、42–43 条 | 第 37 条刻画“三新”产品安全性评估与 60 日审查许可/不予许可书面说理（附起算日排除 `≤60` 与含起算日 `≤59` 双候选解释及精确分歧域 `d = 60` 见证）；第 38 条禁添药品与药食同源目录物质唯一例外；第 39–40 条核验添加剂生产许可与技术必要性/风险评估双前提；第 42–43 条核验全程追溯与规模化保险政策鼓励。 | `art37_novel_product_review_iff` `art37_start_day_disagree_domain_iff` `art37_start_day_disagreeOn` `art38_medicine_homology_iff` `art39_additive_license_iff` `art40_additive_usage_iff` `art42_traceability_iff` `art43_scale_insurance_iff` |
| 第 44–49 条 | 第 44 条核验主要负责人全面负责、管理人员考核合格上岗与监管随机抽考不得收费；第 45 条锁定接触直接入口食品岗位有碍疾病禁入与年度健康证明；第 46 条四项生产控制；第 47 条分条件变化立即整改与潜在事故风险停产报告二级响应；第 48 条 GMP/HACCP 免费跟踪调查与撤销公告；第 49 条安全间隔期/休药期及蔬菜瓜果茶叶中草药禁剧毒高毒农药。 | `art44_enterprise_management_iff` `art45_health_management_iff` `art46_production_control_iff` `art47_self_inspection_iff` `art48_gmp_haccp_cert_iff` `art49_agri_inputs_iff` |
| 第 50–53 条 | 第 50 条核验进货查验、无合格证食品原料依标检验，并用精确公历 `TimePeriod.Ymd`（`addMonthsClamped? 6` 与 `addYearsClamped? 2`）刻画保质期满后 6 个自然月/无明确期 2 个自然年保存期（附起算日双候选解释与分歧域见证）；第 51、53 条直接衔接第 50 条保存期，第 53 条精准刻画统一配送企业总部统一查验记录例外与批发销售记录；第 52 条出厂前依标检验合格准入。 | `art50_incoming_check_iff` `art50_retention_calendar_iff` `art50_retention_disagree_domain_iff` `art50_retention_disagreeOn` `art51_outgoing_record_iff` `art52_release_inspection_iff` `art53_operator_records_iff` |
| 第 54–62 条 | 第 54 条贮存清库与散装贮存标示；第 55 条餐饮待加工查验直接衔接第 34 条第 6 项禁令；第 56–58 条设施维护、集中用餐单位订餐持证与当餐加工及集中消毒单位逐批检验独立包装标示；第 59–60 条食品添加剂出厂与进货记录衔接第 50 条保存期；第 61–62 条市场开办者查证与网络第三方平台实名登记、查证、一般制止报告及严重违法立即停止平台服务二级响应。 | `art54_storage_iff` `art55_catering_raw_material_iff` `art56_catering_facility_iff` `art57_institutional_dining_iff` `art58_disinfection_unit_iff` `art59_additive_outgoing_record_iff` `art60_additive_incoming_record_iff` `art61_market_organizer_iff` `art62_online_platform_iff` |

### 三、食用农产品市场销售、标签说明书广告与特殊食品（第 64–83 条）

模块：`CnLaw.Semantics.Administrative.FoodSafetyDisjoint.LabelsAdsAndSpecialFoods`

| 条款 | 改变结论的关键事实与边界 | 公开证明 |
| --- | --- | --- |
| 第 64–66 条 | 第 64 条批发市场自检或委托合规机构抽检与不达标立即停售报告；第 65 条食用农产品销售者进货记录精确公历 6 个自然月保存期；第 66 条入市食用农产品保鲜防腐及包装材料符合国标。 | `art64_wholesale_market_test_iff` `art65_edible_agri_record_iff` `art66_agri_preservative_iff` |
| 第 67–73 条 | 第 67 条预包装食品九项标签、特定人群营养成分附加标明与国标特别规定优先；第 68–70 条散装销售标示、转基因显著标示、添加剂标签精准转致第 67 条第 1 款第 1–6、8、9 项；第 71–72 条禁虚假与疾病宣称、货签不符不得上市与依警示销售；第 73 条精准区分监管/检验/行业协会绝对禁止推荐与消费者组织仅禁收费或牟利推荐。 | `art67_prepackaged_label_iff` `art68_bulk_sale_label_iff` `art69_gmo_label_iff` `art70_additive_label_iff` `art71_label_truthfulness_iff` `art72_warning_sale_iff` `art73_food_advertising_iff` |
| 第 74–80 条 | 第 74–75 条特殊食品严格监管、保健功能科学依据与目录原料专用于保健食品；第 76 条保健食品“国务院注册 / 国务院备案（首次进口维生素矿物质等） / 省级备案”三轨分流及出口国准许上市前提；第 77–80 条注册审评目录纳入、标签“本品不能代替药物”声明、保健食品广告衔接第 73 条第 1 款与省级批准、特医食品注册及适用药品广告法。 | `art74_special_food_scope_iff` `art75_health_food_basis_iff` `art76_health_food_track_iff` `art77_health_food_dossier_iff` `art78_health_food_label_iff` `art79_health_food_ad_iff` `art80_fsmp_iff` |
| 第 81–83 条 | 第 81、82 条完整落实 2025 年修正新增的“婴幼儿配方液态乳”与婴幼儿配方乳粉并列实行国务院配方注册、严禁分装生产与同企同配方多品牌及注册人备案人真实性责任与商业秘密保护；第 83 条特殊食品企业强制 GMP 自查并向县级提交自查报告。 | `art81_infant_formula_iff` `art82_special_food_registrant_iff` `art83_special_food_gmp_iff` |

### 四、食品检验与食品进出口（第 84–86、89–101 条）

模块：`CnLaw.Semantics.Administrative.FoodSafetyDisjoint.InspectionImportExport`

| 条款 | 改变结论的关键事实与边界 | 公开证明 |
| --- | --- | --- |
| 第 84–86、89–90 条 | 第 84 条食品检验机构资质认定与法律另有规定例外及报告同等效力；第 85–86 条指定检验人独立客观检验与机构公章加检验人签名或盖章双签负责制；第 89–90 条生产企业自检/委托双路径、协会消费者必选合规机构及食品添加剂检验准用。 | `art84_testing_agency_iff` `art85_inspector_duty_iff` `art86_report_signature_iff` `art89_entrusted_testing_iff` `art90_additive_testing_iff` |
| 第 91–95 条 | 第 91–92 条国家出入境检验检疫部门监管与进口国标、口岸检验随附证明；第 93 条无国标食品暂予适用标准审查及涉“三新”进口直接调用第 37 条决定合规；第 94 条进口商审核（不合格不得进口）与发现风险停进召回；第 95 条口岸与国内市场严重问题双向预警通报处置。 | `art91_import_export_authority_iff` `art92_import_compliance_iff` `art93_no_national_std_import_iff` `art94_importer_audit_iff` `art95_import_emergency_iff` |
| 第 96–101 条 | 第 96 条区分贸易商备案与境外食品生产企业注册及虚假材料/自身原因致重大事故强制撤销注册并公告；第 97 条进口预包装食品强制中文标签说明书（不符不得进口）；第 98 条进口销售记录直接衔接第 50 条第 2 款保存期；第 99–101 条出口符合进口国标准或合同要求与备案、不良信用记录加强检疫及境外体系评估审查。 | `art96_overseas_registration_iff` `art97_import_chinese_label_iff` `art98_importer_records_iff` `art99_export_food_iff` `art100_import_export_info_credit_iff` `art101_foreign_system_eval_iff` |

### 五、食品安全事故处置与监督管理（第 102、106–121 条）

模块：`CnLaw.Semantics.Administrative.FoodSafetyDisjoint.AccidentsAndSupervision`

| 条款 | 改变结论的关键事实与边界 | 公开证明 |
| --- | --- | --- |
| 第 102、106–108 条 | 第 102 条政府应急预案五要素备案与企业处置方案；第 106 条精确区分一般事故设区的市级以上调查与跨两省以上（`provincesInvolved ≥ 2`）重大事故由国务院食安监管部门调查；第 107–108 条“事故单位 + 监管/检验/认证机构人员”双轨追责与禁止阻挠干涉。 | `art102_emergency_plan_iff` `art106_accident_investigation_iff` `art107_investigation_scope_iff` `art108_investigation_coop_iff` |
| 第 109–114 条 | 第 109 条风险分级与年度计划四项法定重点；第 110 条五项检查权及有证据查封扣押与违法场所查封要件；第 111 条标准制修订前临时限量与检验方法；第 112 条快检可能不达标送第 87 条检验与确定不达标作处罚依据二阶段规则；第 113–114 条信用档案不良记录增频/情节严重通报金融机构及隐患责任约谈整改双项入档。 | `art109_annual_supervision_plan_iff` `art110_inspection_powers_iff` `art111_interim_limits_iff` `art112_rapid_testing_iff` `art113_credit_archive_iff` `art114_operator_interview_iff` |
| 第 115–117 条 | 第 115 条投诉举报按是否属本部门职责分流受理或移交书面通知、查证属实奖励保密及内部举报人反打击报复；第 116 条执法人员考核准入与执法投诉核查；第 117 条本级约谈部门负责人与上级约谈地方政府负责人及纳入评议考核记录。 | `art115_complaint_whistleblower_iff` `art116_enforcement_staff_iff` `art117_govt_interview_iff` |
| 第 118–121 条 | 第 118 条统一信息平台中央专属发布权与特定区域风险警示/重大事故省级例外（未经授权禁发）；第 119–120 条逐级或必要时直报国务院、三部门互通、禁编造散布虚假信息与误导信息立即核实澄清；第 121 条行移刑、刑移行（含监察机关）及检验认定无害化处理协助三轨闭环。 | `art118_info_publication_iff` `art119_info_reporting_iff` `art120_false_info_control_iff` `art121_criminal_admin_bridge_iff` |

### 六、法律责任（互斥条款）与附则（第 127、129、137–147、149–154 条）

模块：`CnLaw.Semantics.Administrative.FoodSafetyDisjoint.LiabilityAndSupplementary`

| 条款 | 改变结论的关键事实与边界 | 公开证明 |
| --- | --- | --- |
| 第 127、129、137 条 | 第 127 条小作坊摊贩适用省级处罚办法；第 129 条出入境检验检疫机构依第 124 条（四类实质违法）与第 126 条（记录审核违规）双轨转致；第 137 条虚假监测评估信息撤职开除与有执业资格吊销证书。 | `art127_small_vendor_penalty_iff` `art129_import_export_penalty_iff` `art137_false_monitoring_iff` |
| 第 138–141 条 | 第 138、139 条以精确整数分刻画检验费/认证费不足 1 万元处 5 万–10 万元、满 1 万元处 5–10 倍罚款（证出 1 万元临界连续单调性），并以精确公历 `addYearsClamped? 10` 刻画第 138 条开除后 10 年禁业（附起算日双候选解释与 `DisagreeOn` 见证）、终身禁业及连带赔偿；第 140 条直接衔接第 73 条第 2 款违规推荐追责与暂停销售后仍销售精确 2 万–5 万元罚款；第 141 条虚假信息治安及媒体行政民事责任。 | `art138_false_test_report_iff` `art138_139_fee_threshold_continuous_and_monotone` `art138_ban_disagree_domain_iff` `art138_ban_disagreeOn` `art139_false_certification_iff` `art140_food_ad_liability_iff` `art141_false_info_liability_iff` |
| 第 142–147、149 条 | 第 142–145 条刻画地方政府与食安/卫生/农业部门分级处分梯度、严重后果引咎辞职及第 145 条“造成不良后果”门槛；第 146 条违法执法赔偿处分；第 147 条以精确整数分证成财产不足时民事赔偿绝对优先于罚款罚金；第 149 条刑事责任保留。 | `art142_local_govt_severe_iff` `art143_local_govt_general_iff` `art144_dept_severe_iff` `art145_dept_adverse_iff` `art146_unlawful_enforcement_iff` `art147_civil_priority_iff` `art149_criminal_reservation_iff` |
| 第 150–154 条 | 第 150 条精准界定“食品”（排除以治疗为目的物品）、“食品安全”与“食品安全事故”；第 151 条转基因与食盐未作规定补充适用其他法律法规；第 152 条五类特殊领域立法监管权限一一对应；第 153–154 条国务院体制调整授权与 2015-10-01 原施行日精确公历边界。 | `art150_statutory_definitions_iff` `art151_gmo_salt_fallback_iff` `art152_special_regimes_iff` `art153_system_adjustment_iff` `art154_commencement_iff` |

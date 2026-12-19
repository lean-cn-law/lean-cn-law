## 中华人民共和国慈善法全法语义建模与反例证明

[《中华人民共和国慈善法》](https://mzt.fj.gov.cn/mgj/flfg/202409/t20240906_6513071.htm) · `cn_06_024` · 2023-12-29 修正，[2024-09-05 施行](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=99528)

本专题在既有四个慈善法模块（`Charity.Governance`、`Charity.Fundraising`、`Charity.DonationAgreement`、`Charity.FoundationSpending`，已覆盖 19 条）之外，于独立目录 `CnLaw/Semantics/Social/CharityLaw/` 下按章分设八个纯内核 Lean 4 模块，补齐全部剩余 106 条并深化 12 条的关键款项与边界争议（全法 125 条全覆盖），统一复用既有版别家族 `CnLaw.Semantics.CharityFundraising.family`（`.v2023`）。全部按月或按年计期的法定期间均调用 `CnLaw.Kernel.TimePeriod` 精确公历计算，金额均采用人民币整数“分”，无跳步占位（0 `sorry`）且不依赖外部数学库。

### 一、总则与慈善组织（`GeneralScope`）

模块 `CnLaw.Semantics.Social.CharityLaw.GeneralScope` · 覆盖第 1–8、10.2–3、11–13、14.1、15–20 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 1–2 | 明列慈善组织、捐赠人、志愿者、受益人四类受保护参与主体；自然人、法人和非法人组织开展慈善或相关活动适用本法，其他法律有特别规定时优先适用特别法。 | `participant_protection_iff`, `lex_specialis_overrides_general`, `special_law_triggers_deference` |
| 3–5 | 枚举六类法定慈善活动并标出第 41 条（第 1–3 项）与第 93 条（第 1–2 项）的转引分层；合法、自愿、诚信、非营利四项原则与四项禁止性红线须同时满足。 | `charity_activity_iff`, `charity_category_tier_split`, `conduct_compliance_iff`, `national_encouragement_iff` |
| 6–8 | 区分国务院民政部门全国主管、县级以上地方民政部门辖区主管、部门协同及仅在设有业务主管单位时触发的指导监督义务；每年 9 月 5 日“中华慈善日”经公历有效性校验；枚举基金会、社会团体、社会服务机构三类组织形式。 | `authority_supervising_unit_conditional`, `local_mca_requires_jurisdiction`, `china_charity_day_iff`, `charity_org_status_iff` |
| 10.2–3, 11–13 | 既设非营利组织申请认定为慈善组织基期为 20 日，经国务院民政部门批准最多延长 60 日（总计不超 80 日）；十项章程必备事项全称校核；内部治理与国家统一会计制度；年度双报告六项必备内容（含募捐成本与境外合作）。 | `recognition_ordinary_and_cap`, `recognition_extension_iff`, `charter_compliance_iff`, `governance_accounting_iff`, `annual_report_compliance_iff` |
| 14.1, 15, 16 | 关联方禁害三类法益、第 15 条三项活动红线；第 16 条以公历五年精确计算负责人禁任期，并列建模“自刑罚执行完毕之日起未逾五年”的字面口径与目的扩张口径，证成缓刑考验期/服刑期内的跨解释分歧（待法学复核线索 `0eeff64a2626`）。 | `related_party_harm_iff`, `art15_violation_iff`, `art16_probation_divergence_and_leap_calendar` |
| 17–20 | 五项应当终止事由（第 3 项“连续二年未从事慈善活动”经公历二年闰年边界证明：2023-03-01 至 2025-02-28 满 730 日仍未满二年）；终止后 30 日内成立清算组与法院指定兜底；证成第 18 条第 3 款在合格受让慈善组织集合为空时字面处置无解（待法学复核线索 `e7129b60f5b0`），并与《民法典》第 95 条近似公益兜底对照；行业组织职责与国务院制定具体办法授权。 | `art17_two_year_leap_calendar_boundary`, `liquidation_30day_and_court_fallback`, `art18_empty_recipient_deadlock`, `industry_assoc_duties_iff`, `state_council_rulemaking_iff` |

### 二、慈善募捐与慈善捐赠（`FundraisingAndDonations`）

模块 `CnLaw.Semantics.Social.CharityLaw.FundraisingAndDonations` · 覆盖第 21、22.2、23–25、27.2、28、31–38、39.2、40.2、41.2、42.1、43 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 21, 22.2, 23 | 区分公开募捐与定向募捐；其他法律、行政法规授权公开募捐的非营利组织由县级以上民政部门直接发证；募捐箱与线下义演义卖跨原登记辖区须“确有必要”并报活动地县级以上民政部门备案，媒体发布及捐赠人捐赠不受地域限制。 | `fundraising_definition_iff`, `direct_cert_issuance_iff`, `territorial_offline_vs_media` |
| 24–25, 27.2, 28 | 募捐方案九项要素与事前备案（或第 73 条应急补办）；现场/载体显著位置五项公示；指定互联网公开募捐服务平台三项服务与三项禁令（不得无正当理由拒绝、不得收费、不得插播商业广告及链接）；媒体、网络服务商与电信运营商须同时验证登记证书与公募资格证书。 | `fundraising_plan_iff`, `onsite_publicity_iff`, `internet_platform_compliance_iff`, `media_verification_requires_both_certs` |
| 31–33 | 分别刻画第 31 条知情权与禁虚构欺诈、第 32 条禁摊派与禁妨碍公共秩序、第 33 条绝对禁止假借慈善名义或假冒慈善组织骗取财产。 | `art31_anti_deception_iff`, `art32_anti_apportionment_and_order_iff`, `art33_fake_charity_fraud_iff` |
| 34–38, 39.2, 40.2 | 自愿无偿赠与定义与双渠道捐赠；六类合法财产、实物使用价值与安全卫生环保标准、企业自有产品责任；经营性活动公益承诺三步义务（事前协议、事后履约、社会公开）；财政统一监（印）制票据与匿名/放弃记录；书面协议六项要素及禁止借慈善捐赠违规宣传烟草或禁宣产品。 | `art34_donation_voluntary_gratuitous_iff`, `donation_definition_and_channel_iff`, `physical_goods_require_standards`, `commercial_pledge_iff`, `receipt_branch_iff`, `written_agreement_contents_iff`, `prohibited_promotion_iff` |
| 41.2, 42.1, 43 | 针对互联网公开承诺捐赠后的经济恶化免除程序，并列建模捐赠人住所地、受赠慈善组织登记地、平台运营地三种“公开承诺捐赠地”解释，证成跨城场景下任意两解释存在分歧且无单一地点达成跨解释一致结论（待法学复核线索 `2cf832569d27`）；捐赠人查询复制权与慈善组织主动反馈义务；国有企业捐赠须经国资批准与备案。 | `art41_internet_venue_divergence`, `donor_feedback_independent_of_query`, `soe_donation_iff` |

### 三、慈善信托与慈善财产（`TrustsAndProperty`）

模块 `CnLaw.Semantics.Social.CharityLaw.TrustsAndProperty` · 覆盖第 44、45.2、46–47、49–55、57–61 条及民发〔2024〕76 号配套标准

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 44–47, 49–51 | 慈善信托四要件；未按第 45 条七日备案明确不享受税收优惠；委托人与受托人（含工作人员）利害关系人回避；受托人严格限定为慈善组织或信托公司；受托人至少每年一次向备案民政部门报告并公开；信托监察人以自己名义起诉权；第五章→慈善法其他条款→《信托法》三级适用顺位。 | `charity_trust_def_iff`, `trust_tax_gate_requires_timely_filing`, `trust_beneficiary_compliance_iff`, `non_statutory_trustee_rejected`, `trustee_annual_report_at_least_once`, `supervisor_independent_standing_iff`, `trust_cascade_partition` |
| 52–55, 57 | 三类慈善组织财产来源及全部用于慈善、严禁内部分配与侵占红线；不易储运实物拍卖变卖净收入核算（毛收入减必要费用）；复用内核表决原语精确刻画重大投资经决策机构全体组成人员三分之二以上同意（4 人机构 2 票未过、3 票通过，总人数为 0 失败关闭），排除政府资助财产、协议禁投财产及人员在被投企业兼职取酬；项目设计与跟踪监督。 | `art52_all_three_property_sources_covered`, `property_exclusivity_iff`, `inkind_auction_net_proceeds_iff`, `art55_major_investment_two_thirds_iff`, `project_management_iff` |
| 58–60 | 完整法源绑定下对比第 58 条项目结余“未规定或者未约定”字面析取与体系合取两种读法，证成单方有约定时直接分歧（待法学复核线索 `ef5a6e5e51ca`）；受益人选择公开公平公正与管理人员关联回避；受益人违约两阶救济（要求改正→拒不改正时解除协议并要求返还）。 | `art58_disjunctive_vs_conjunctive_divergence`, `art59_beneficiary_selection_iff`, `beneficiary_remedy_two_stage_iff` |
| 61 及民发〔2024〕76 号 | 补全第 61 条第 1 款特殊情况难以符合规定时向原登记民政部门报告并向社会公开说明的程序义务（不直接等同于自动实体豁免）与第 3 款单项捐赠协议优先路径（无单项协议约定时仅表示第 3 款路径未触发而非违约，存在单项协议约定时保留遵循/违约/待定三态）；精确建模民发〔2024〕76 号第 5、9、10 条四档全额比例标准，证成资金类慈善信托净资产在 100 万、500 万、1000 万元临界点增加 1 分时，最低年度支出分别骤降 1 万、5 万、10 万元，管理费用上限分别骤降 1 万、2.5 万、5 万元，且 1 万元以下管理费用豁免存在 1 分断崖（待法学复核）。 | `art61_escape_requires_both_report_and_public_notice`, `art61_escape_and_override_complete_iff`, `art61_single_agreement_three_states`, `art61_trust_spending_and_fee_cliffs`, `art61_trust_cash_schedule_complete` |

### 四、慈善服务与应急慈善（`ServicesAndEmergency`）

模块 `CnLaw.Semantics.Social.CharityLaw.ServicesAndEmergency` · 覆盖第 62–72、74 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 62–66 | 三类慈善服务提供模式（自行、志愿者、委托专长组织）；受益人与志愿者双重人格尊严与隐私保护；专门技能服务触发国家/行业标准及志愿者培训；招募信息全量公示与风险告知；实名登记与应志愿者要求无偿、如实出具志愿服务记录证明。 | `charity_service_def_iff`, `service_dignity_privacy_iff`, `specialized_skill_triggers_standards_and_training`, `volunteer_recruitment_mandatory_iff`, `volunteer_certificate_triggered_by_request` |
| 67–69 | 慈善组织按年龄、文化程度、技能和身体状况适配安排与志愿者服从管理培训双向义务；安排志愿者参与可能发生人身危险的服务前须先行购买人身意外伤害保险。 | `volunteer_fitness_and_discipline_iff`, `art68_volunteer_management_and_training_iff`, `hazardous_service_requires_prior_insurance` |
| 70–72, 74 | 重大突发事件政府协调机制四要素与社会力量有序参与；应急公开募捐在应急处置与救援阶段至少每五日公开一次接收情况（第 5 日合规、第 6 日超期，非应急阶段不触发五日频率）；县级以上便利条件与乡/村/居力所能及协助两级分工。 | `emergency_coord_iff`, `art71_charity_guided_participation_iff`, `art72_five_day_disclosure_iff`, `logistics_two_tier_iff` |

### 五、信息公开（`InformationDisclosure`）

模块 `CnLaw.Semantics.Social.CharityLaw.InformationDisclosure` · 覆盖第 75–82 条及《慈善组织信息公开办法》第 12–13 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 75–78 | 统一慈善信息平台四款体制；政府九类法定公开事项全称枚举；真实、完整、及时三要素；慈善组织基础信息与年报公开，证成财务会计报告强制审计仅适用于具有公开募捐资格的慈善组织。 | `unified_platform_duties_iff`, `gov_disclosure_all_nine_iff`, `disclosure_quality_iff`, `art78_audit_only_for_public_fundraising_charities` |
| 79 | 采用精确公历月计算六个月与三个月周期，证成 2025-01-01 至 2025-07-01 虽达 181 天仍未超过六个公历月（固定 180 天近似会误触发阶段公开），2025-07-02 方超过六个月；并列对比第 79 条逗号作用域字面读法与《慈善组织信息公开办法》第 12–13 条（所有公开募捐与项目结束后三个月内均须公开）。 | `art79_calendar_six_months_and_companion_resolution` |
| 80–82 | 定向募捐向捐赠人及时告知；向受益人告知资助标准、流程与规范；第 82 条涉国家秘密、商业秘密、个人隐私及捐赠人/信托委托人不同意公开的识别联系信息绝对禁止公开，优先阻断一般公开义务。 | `art80_targeted_notice_iff`, `art81_beneficiary_notice_iff`, `art82_confidentiality_overrides_general_disclosure` |

### 六、促进措施（`PromotionMeasures`）

模块 `CnLaw.Semantics.Social.CharityLaw.PromotionMeasures` · 覆盖第 83–102 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 83–90 | 发展规划、需求信息与跨部门共享机制；慈善组织、慈善信托（受第 45 条七日备案门禁制约）与受益人税收优惠及部门及时办理；企业公益捐赠超当年限额部分顺次结转以后三个纳税年度并全称证成总额守恒与第 4 年失效；境外捐赠物资减免关税和进口环节增值税。 | `gov_planning_sharing_iff`, `art84_cross_dept_info_sharing_required`, `art85_unfiled_trust_does_not_trigger_tax_handling`, `art86_charity_org_tax_preference_iff`, `art87_carryforward_conservation`, `art87_overseas_goods_iff`, `trust_tax_preference_gated_by_art45`, `art89_beneficiary_tax_preference_iff`, `art90_timely_tax_procedure_iff` |
| 91–93 | 四类非货币财产权利转让免征行政事业性费用仅限“向慈善组织捐赠”（排除直接向受益人捐赠）；三类特殊优惠领域枚举；慈善服务设施用地严格限定于第 3 条第 1–2 项（排除第 3–6 项）且非经法定程序不得改变用途。 | `art91_direct_donation_not_fee_exempt`, `art92_special_incentive_iff`, `art93_land_strictly_limited_to_art3_items_1_and_2` |
| 94–102 | 金融支持、政府购买服务须对象合格且依法公开、社区慈善、学校教学与媒体公益宣传、社会场所支持；捐赠人冠名权须经受益人同意且法定需批准的从其规定；表彰、信用激励与涉外捐赠合作批准备案程序。 | `art94_financial_service_support_iff`, `art95_gov_purchase_requires_procurement_disclosure`, `art96_community_charity_support_iff`, `art97_school_and_media_obligations`, `art98_venue_facilitation_iff`, `art99_naming_requires_beneficiary_consent_and_approval`, `art100_commendation_eligibility_iff`, `art101_credit_incentive_inclusion_iff`, `art102_overseas_requires_approval_and_filing` |

### 七、监督管理与附则（`SupervisionAndEnforcement`）

模块 `CnLaw.Semantics.Social.CharityLaw.SupervisionAndEnforcement` · 覆盖第 103–108、122–125 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 103–105 | 县级以上民政部门五项监管措施枚举、约谈与联合调查；第 104 条第 1 款第 4 项查询金融账户须经本级政府批准，且字面仅列慈善组织而未列慈善信托受托人（待法学复核）；第 105 条检查调查人员不得少于二人且须出示合法证件与通知书。 | `art103_supervision_iff`, `art104_account_query_approval_and_trustee_asymmetry`, `art105_at_least_two_officers_iff` |
| 106–108 | 信用记录覆盖慈善组织、负责人与慈善信托受托人并公开，第三方评估四维度并公开；行业自律规范；普遍投诉举报及时调查处理与社会舆论监督。 | `art106_credit_and_eval_iff`, `art107_self_regulation_iff`, `art108_complaint_channel_iff` |
| 122–125 | 城乡社区组织、单位互助互济严格限于本社区、本单位内部；非慈善组织开展力所能及慈善活动；第 124 条个人求助真实性义务与国务院民政部门指定求助平台查验公开义务（明示不直接适用第 114 条互联网公募平台罚则，属授权另行制定具体管理办法的有意留白）；第 125 条 2016 原施行日与 2024-09-05 修正施行日分期边界。 | `art122_mutual_aid_strictly_internal`, `art123_other_org_charity_iff`, `art124_platform_duties_and_art114_separation`, `art125_temporal_phases_boundary` |

### 八、法律责任（`LegalLiability`）

模块 `CnLaw.Semantics.Social.CharityLaw.LegalLiability` · 覆盖第 109–121 条

| 条款项 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 109–110 | 第 109 条三类严重违法及情节严重吊销；第 110 条第 1 款九项违法及逾期停业整改、第 2 款涉密转致；针对第 110 条第 3 款“有前两款规定的情形，经依法处理后一年内再出现前款规定的情形”中的“前两款”与“前款”跨款指代不对称，结合精确公历一年窗口证成字面读法与体系读法在第 1 款一年内再犯时直接分歧（待法学复核）。 | `art109_serious_triggers_revocation`, `art110_para3_qiankuan_vs_qianliangkuan_divergence` |
| 111–113 | 六项违法募捐退还收缴及吊销公募证后精确公历五年禁申期；第 112 条直接责任人员 2–20 万元罚款与情节严重 1–5 年管理人员禁任期（并证成第 110 条第 1 款首违时组织无罚款而个人字面即处 2–20 万元罚款的裁量不对称）；第 113 条擅自公募情节严重罚款与假冒慈善骗财归公安机关查处。 | `art111_five_year_reapply_bar_calendar`, `art112_fine_bounds_and_org_personal_asymmetry`, `art113_fine_requires_serious` |
| 114–118 | 第 114 条指定平台责令改正限省级以上民政、取消指定专属国务院民政，未经指定平台由县级以上民政会同网信与工信处理；第 115–117 条对比骗税须情节严重吊销与危安直接强制吊销；第 118 条慈善信托五项封闭罚则与 2–20 万元个人罚款（同时证成第 48 条受托人变更七日重备未列入第 118 条封闭清单）。 | `art114_provincial_and_state_council_competence`, `art115_overdue_stop_activity_iff`, `art116_vs_art117_revocation_threshold`, `art117_national_security_mandatory_revocation_iff`, `art118_closed_list_and_fine_bounds` |
| 119–121 | 慈善服务致第三人损害时慈善组织对外担责且仅对志愿者故意或重大过失享有追偿权（一般过失不得追偿），志愿者因不可抗力受损触发适当补偿；公职人员六类失职追责；治安管理处罚与刑事责任衔接。 | `art119_ordinary_negligence_no_recourse_and_force_majeure`, `art120_official_sanction_iff`, `art121_bridge_iff` |

### 模型边界与复核说明

本专题全部模型均属单部法律静态规则与多解释对照形式化，不替代个案事实认定、行政处罚裁量权基准（如民发〔2025〕61 号）或有权机关正式解释。文中涉及的第 16 条第 2 项缓刑期空档、第 18 条第 3 款无合格受让人空白、第 41 条第 2 款互联网承诺报告地连接点分歧、第 58 条“或者”德摩根冲突、第 61 条第 4 款配套民发〔2024〕76 号全额阶梯断崖、第 104 条第 1 款第 4 项金融账户查询主体不对称、第 110 条第 3 款“前两款/前款”跨款指代不对称、以及第 118 条未涵摄第 48 条变更重备义务，均诚实保留为待人工法学复核线索，区分立法技术瑕疵、待补解释空白与立法有意留白。独立的逐条原文—规则机器核验（NormVerify）与专家法学复核待后续开展。

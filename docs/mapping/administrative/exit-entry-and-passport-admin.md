## 出境入境管理与护照制度全条文深度建模及跨法边界检验

本专题补齐两部行政法律中尚未建模的全部 **97 个条文**（与既有模块 `EntryExit.StayAndResidence`、`EntryExit.DetentionAndRepatriation`、`Passport.Issuance` 及 `PublicServices.Identity` 零重叠衔接），实现两法全部现行有效条文 100% 深度形式化：

- [《中华人民共和国出境入境管理法》](https://www.nia.gov.cn/n741440/n741547/c1013311/content.html)（`cn_04_058`），2012-06-30 通过，2013-07-01 施行，本次新增第 1–14、15–28、31、35–38、40–49、50–57、65–88、89–93 条共 80 条（连同既有 13 条合计 93/93 条）。
- [《中华人民共和国护照法》](https://www.nia.gov.cn/n741440/n741547/c1014017/content.html)（`cn_04_048`），2006-04-29 通过，2007-01-01 施行，本次新增第 1、2、5、8、9、12、15、17–26 条共 17 条（连同既有 9 条合计 26/26 条）。

全部 157 处法定原文引句均逐字核对自官方公开文本及固定镜像 `lexifina/china-law@8cfb75cf`；配套跨规范核对涵盖《中华人民共和国外国人入境出境管理条例》（第 21、29 条）与公安部《中华人民共和国普通护照和出入境通行证签发管理办法》（第 17、27 条）。全部模块置于 `CnLaw.Semantics.Administrative.ExitEntryAndPassport.*`。

### 一、模块与条文映射总览

| 模块 | 覆盖法律与条文 | 核心规则与关键边界 | 代表性证明 |
| --- | --- | --- | --- |
| `GeneralAndCitizens` | 《出境入境管理法》第 1–14、89–93 条（19 条） | 四类适用范围、两部/边检/地方公安分工与委托、开放口岸与特批地点及货物边检通知海关、公民护照/前往国签证豁免/海员证、六项不准出境、华侨回国定居双渠道与七类境内身份证明事务、本法专属“出境/入境/外国人”定义、外交特权豁免特别法优先、2013-07-01 施行与废止 1985 年两法 | `art2Applicability_iff`、`art6PortBorderControl_spec`、`art9DestinationPermit_iff`、`art12CitizenExitBan_iff`、`art89StatutoryTerms_spec`、`art91DiplomaticPrecedence_iff`、`art93Commencement_boundary` |
| `ForeignerVisaAndEntry` | 《出境入境管理法》第 15–28 条（14 条） | 四类签证及外交部/国务院制定权限分立、口岸签证一次入境与 30 日上限、第 21 条六项拒签与不说明理由（并联核第 16、21、91 条体系顺位）、24 小时过境免签不离口岸、15 日临时入境与三方保证、第 25 条不准入境精确转致第 21 条第 1–4 项（不含第 5–6 项）、第 28 条不准出境含移管被判刑人但书与拖欠工资禁令 | `art16Rulemaking_partition`、`art16_art21_art91_tension_resolved`、`art20PortVisa_boundary`、`art22Transit24h_boundary`、`art23TemporaryEntry_boundary`、`art25_excludes_art21_items5_and_6`、`art28TreatyTransfer_exception` |
| `StayWorkAndPermanentResidence` | 《出境入境管理法》第 31、35–38、40–49 条（15 条） | 居留证件五项拒发与第 31 条第 2 款停留变居留（须设区的市级以上批准，仅解除第 1 项签证类别障碍不豁免造假等第 2–5 项）、第 36 条五类最终决定、第 37 条事由相符与届满离境（衔接第 29 条第 3 款累计延长封顶）、年满 16 周岁随身持证查验、婴儿 60 日登记、在华工作双证（对比第 48 条永久居留工作权）、三类非法就业、限居迁离、难民两阶段持证与永久居留公安部审批/取消 | `art31Conversion_scope_and_limits`、`art30_art31_filing_does_not_override_refusal`、`art36IsFinalDecision_iff`、`art37_art29_cap_reached_forces_departure`、`art38CarryDuty_age16_boundary`、`art40BirthReg_60day_boundary`、`art41WorkDualPermit_requires_both`、`art41WorkDualPermit_spec`、`art48PermanentResidentRights_spec`、`art49PermanentResidenceRevoke_iff` |
| `TransportAndInvestigation` | 《出境入境管理法》第 50–57、65–69 条（13 条） | 首抵/末离口岸检查与管制窗口禁令、提前申报、入境承运人载离不准入境人员、三类边检监护、登轮证与船舶搭靠、非开放口岸不可抗力紧急例外三要件、交通工具禁止出入境与情形消失强制立即放行、代理双层备案、不准出入境决定通知与撤销、第 66 条两名同性别人员人身检查护栏、证件作废无效与冒用收缴、裁量扣押与强制扣押二分、三机关真伪认定；并补证第 61 条身份不明限制期限架空与第 63 条遣送前羁押无期限上限 | `art50TransportInspection_spec`、`art55NonOpenPort_emergency_iff`、`art56Release_complement`、`art65BanNotice_revocation_requires_both`、`art66BodySearch_safeguards`、`art67Impersonated_confiscable_even_if_valid`、`art68PoliceSeizure_distinction`、`art61_unidentified_restriction_defeats_60day_cap`、`art63_pre_repatriation_custody_unbounded_for_all_days` |
| `LegalLiabilityAndDefects` | 《出境入境管理法》第 70–88 条（19 条） | 县级以上公安/边检默认处罚权与出入境管理机构 5,000 元限额、第 71–85 条全量精确分单位罚则（含第 71 条严重档“可以并处”最低罚款归零及全分量全称刻画、第 75 条公历 6 个月至 3 年拒发与事由收窄、第 78 条按日 500 元 20 日封顶及 10 日管辖分界与全分量全称刻画、第 80 条对任意人数、严重位及违法所得三态全称锁定三项封顶乘算等式、就业者一般/严重档罚款与拘留及按违法所得三态决定的没收配置、第 81 条公安部驱逐出境终局与公历 10 年禁入境含 `2024-02-29` 闰日边界、第 83 条第 2 款无总额封顶线性增长及全分量全称刻画）、第 86 条对任意机关三态与金额的当场决定触发/排除/未决全称刻画及全章可达域、第 87 条 15 日缴款与不限 500 元的当场收缴独立程序环节 | `art70ExitEntryAdmin_5000yuan_boundary`、`art71_serious_optional_fine_floor_below_normal`、`art71IllegalCrossingPenalty_spec`、`art75_calendar_boundaries_and_scope_narrowing`、`art78_saturation_competence_and_guardian_boundaries`、`art78IllegalStayPenalty_spec`、`art80_saturation_and_single_person_contrast`、`art80_boundary_transitions_and_severe_toggle`、`art81_ten_year_calendar_and_mps_exclusivity`、`art82_detention_restricted_to_item1`、`art83_para2_unbounded_linear_growth`、`art83TransportPenalties_spec`、`art86_on_site_500yuan_reachability`、`art86_decision_distinct_from_art87_on_site_collection` |
| `PassportAdministration` | 《护照法》第 1、2、5、8、9、12、15、17–26 条（17 条） | 五类禁止侵害护照行为、普通护照户籍地申请、外交/公务护照持用与七项登记项目（较第 7 条普通护照少“签发地点”）、视读机读与保密、五类办案扣押机关（注明 2018 年《监察法》机构演进）、第 17 条骗取护照与《出境入境管理法》第 73 条跨法多解释分歧证明、第 18 条提供假证/出售护照、第 19 条转致《出境入境管理法》第 71 条（全分量全称锁定转致三态、收缴三态及一般/严重档独立数值区间，区分未证与双否）、工作人员六项处分、式样监制与收费上缴国库、旅行证/出入境通行证/海员证、2007-01-01 施行过渡与跨法终局救济对照 | `art2PassportProtection_iff`、`art9OfficialPassportItems_count_is_7`、`art15CaseSeizure_spec`、`art17_vs_art73_cross_law_divergence`、`art18SupplyOrSellPassport_spec`、`art19_routes_cleanly_to_art71`、`art21DesignAndProduction_partition`、`art26Commencement_boundaries`、`cross_statute_finality_contrast` |

### 二、显性证明的跨条文结构特征与待复核线索

全部证明严守“如实呈现文本、不借增设原文外条件隐藏冲突”原则，并审慎区分立法技术问题、待补解释空白与立法政策设计，最终定性交由法学复核：

1. **《护照法》第 17 条 × 《出境入境管理法》第 73 条跨法多解释分歧**（`art17_vs_art73_cross_law_divergence`）：对“弄虚作假骗取中国护照且情节严重（尚不构成犯罪）”一案，特别法口径（《护照法》第 17 条及公安部《普通护照和出入境通行证签发管理办法》第 27 条）最高仅处 5,000 元罚款、0 日拘留；后法口径（《出境入境管理法》第 11、73 条）则可处 10–15 日拘留并处 5,000–20,000 元罚款。模型以多解释内核并列两项现行开放候选并证明二者严格分歧，属待法学复核的跨法竞合空白。
2. **《出境入境管理法》第 75 条 × 第 12 条第 4 项及《护照法》第 14 条遣返事由范围不对称**（`art75_calendar_boundaries_and_scope_narrowing`）：第 12 条第 4 项与《护照法》第 14 条均并列涵摄“非法出境、非法居留、非法就业”三类遣返，且第 12 条第 4 项仅泛称“未满不准出境规定年限”；而第 75 条字面仅针对“出境后非法前往其他国家或者地区被遣返”规定边检收缴及 6 个月至 3 年不予签发，对合法出境后在境外非法居留或非法就业被遣返存在文义收窄。
3. **《出境入境管理法》第 61 条身份不明限制期限架空与第 63 条遣送前羁押无期限节点**（`art61_unidentified_restriction_defeats_60day_cap`、`art63_pre_repatriation_custody_unbounded_for_all_days`）：经交叉核对《外国人入境出境管理条例》第 29 条第 3 款确认，行政法规对不能立即执行遣送/驱逐的羁押亦未设定最长期限或定期复查周期，与第 56 条第 2 款及第 65 条“情形消失即放行/撤销”机制形成制度反差。
4. **第七章罚则算术与权限临界点**（`art71_serious_optional_fine_floor_below_normal`、`art78_saturation_competence_and_guardian_boundaries`、`art80_saturation_and_single_person_contrast`、`art86_on_site_500yuan_reachability`）：精确刻画第 71 条严重档“可以并处”导致强制罚款下限为 0 元（以 5–10 日拘留为主罚）、第 78 条 20 日封顶及第 10/11 日跨第 70 条 5,000 元权限边界、第 80 条 10/20 人饱和封顶与单人聘用（1 万元）低于非法就业个人上限（2 万元），以及第 86 条边检 500 元当场处罚在全章罚则中的精确可达集合。
5. **自动化初筛规范张力逐项核清**：对第 16 条第 2/3 款 × 第 21 条 × 第 91 条、第 30 条第 1 款 × 第 31 条、第 34 条第 1 款 × 第 31 条（并核对《外国人入境出境管理条例》第 21 条停留证件拒发规则）以及第 37 条 × 第 29 条第 3 款五组规范衔接均给出形式化说明，证实其属体系顺位与分工衔接而非逻辑死锁。

### 三、计算口径与模型边界

- 全部金额以整数“分”（`1 元 = 100 分`）精确表达，全部自然月与自然年期间（第 75 条 6 个月至 3 年、第 81 条第 3 款 10 年）均调用内核 `CnLaw.Kernel.TimePeriod.Ymd`（`addMonthsInclusive?`、`addYearsInclusive?`）计算，不使用天数近似。
- 《护照法》第 15 条“行政监察机关”与第 25 条“交通部”均忠实按 2006 年通过文本保留，并在模块说明中注明 2018 年《监察法》及 2008 年国务院机构改革沿革。
- 所有需要外部查明的主体身份、证据材料、行政批准与“情节严重”裁量均以三值逻辑 `FactStatus` 或 `Option` 保留未决，不越界推定审批通过或事实成立。

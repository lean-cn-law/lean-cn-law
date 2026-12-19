## 《中华人民共和国引渡法》与《中华人民共和国国际刑事司法协助法》全法余部条文形式化映射

本专题补齐两部跨国刑事司法协作基础法律的全部未覆盖条文，与仓内既有专题共同实现两部法律逐条实质形式化覆盖：

- [《中华人民共和国引渡法》](https://www.fuxin.gov.cn/content/2020/401131.html)（全国目录 `cn_09_006`，2000-12-28 公布并施行，全法 55 条）：本次新建覆盖余下全部 **40 条**（第 1–6、10–24、27、30、32–35、37、39、41、44–47、49–51、53–55 条），与既有 `Extradition.RequestAssessment`、`Extradition.ExtraditionReview` 及 `Extradition.HandoverAndAuthorization`（15 条）合计 55/55 条。
- [《中华人民共和国国际刑事司法协助法》](http://www.npc.gov.cn/npc/c2/c12435/201905/t20190521_276507.html)（全国目录 `cn_09_010`，2018-10-26 通过并公布施行，全法 70 条）：本次新建覆盖余下全部 **58 条**（第 1–3、5–12、17–32、34–43、45–52、55、57–62、65–70 条），与既有 `InternationalCriminalAssistance.IncomingRequests`、`TransferDetention` 及 `StatutoryPeriods.Proceedings`（12 条）合计 70/70 条。

### 模块索引与核心规则边界

#### 一、《中华人民共和国引渡法》（`cn_09_006`）

| 模块 | 覆盖条款 | 核心要件、边界与反例证明 | 主要公开定理 |
| --- | --- | --- | --- |
| `ExtraditionGeneralAndFiling` | 第 1–6、10–15 条 | 立法宗旨与涉外适用范围；平等互惠与损害主权/安全/社会公共利益绝对禁限；外交部默认联系机关与条约特别规定优先；三类引渡强制措施与术语定义；向外交部申请、请求书四要件、分诉讼/执行双轨附送材料（已执行部分刑期须附证明）、正式签署盖章与译本；**第 14 条特定性原则三项例外与三十日离境宽限期双计日候选口径**（按相对整日差 `d = 核查日 - 事件日`，并列计入首日 `30 ≤ d` 与不含首日相对日序 `30 < d` 两项未核验候选，在 `d = 30` 处证出分歧）；无条约互惠承诺触发边界。 | `art1_all_aims_recognized`、`art3_principles_iff`、`art4_liaison_route_iff`、`art11_request_letter_iff`、`art12_partial_enforcement_requires_certificate`、`art14_specialty_30day_boundary`、`art15_reciprocity_iff` |
| `ExtraditionReviewAndCustody` | 第 16–24、27、30、32–35、37 条 | 外交部形式审查与最高法指定高院审查、最高法复核；多国并发请求优先因素；**第 18 条三十日补正（可延十五日）逾期终止双计日候选口径与强制措施解除衔接空白**（期限起算按相对整日差并列计入首日 `30 ≤ d` / `45 ≤ d` 与不含首日相对日序 `30 < d` / `45 < d` 两项未核验候选，在未延 `d = 30` 与已延 `d = 45` 处分别证出分歧；解除衔接并列严格文义与体系解释两项未核验候选，证出分歧与补丁）；第 20 条三分支路由及正式请求后拘留无固定日上限边界；**第 21 条最高检一个公历月追诉意见通知（采用 `TimePeriod.computePeriodEnd` 精确计算平闰月末截断）**；高院三人合议庭、十日送副本与三十日意见期、财物移交裁定；**第 27 条法院三十日补正逾期后果分歧**；第 30 条紧急引渡拘留与双渠道通报；第 32/35 条引渡逮捕与监视居住分流及人道替代；第 34 条精确二十四小时讯问（`TimePeriod.addHours`）与律师帮助权；第 37 条撤回/放弃立即解除。 | `art16_review_stages_iff`、`art18_termination_boundaries`、`art18_termination_release_gap_and_divergence`、`art21_calendar_month_leap_and_clamp`、`art22_panel_iff`、`art24_ruling_and_property_iff`、`art27_permission_and_overdue_divergence`、`art32_exhaustive_partition`、`art34_24hour_exact_boundary`、`art35_humanitarian_override_iff`、`art37_immediate_release_iff` |
| `ExtraditionExecutionTransitAndOutbound` | 第 39、41、44–47、49–51、53–55 条 | 依法院裁定移交财物及死亡/逃脱时仍可移交；逃回中国重新引渡豁免重交第二节材料；**第 44 条引渡过境五项三态变量全称刻画**（基础范围否定时不误触发，基础范围成立时非航空、有着陆计划、发生计划外着陆任一成立即须请求，三项豁免条件同时满足方免请求，事实不齐保持未定）；外交部过境审批与公安部执行安排、临时羁押；第 47 条五条省级—中央—外交部一一对应报批链；第 49 条对外文书三层规则与基本原则底线；**第 50 条附条件承诺职权分置（外交部、最高检限制追诉、最高法量刑）及司法刚性约束**；公安接收与转交/共同接收；向请求国索赔路径、费用与 2000-12-28 施行日边界。 | `art39_property_handover_iff`、`art41_reextradition_iff`、`art44_transit_request_complete_iff`、`art44_transit_aviation_and_unscheduled_landing`、`art45_transit_duties_iff`、`art47_outbound_track_matching_iff`、`art49_outbound_docs_complete_iff`、`art50_assurance_authority_complete_iff`、`art51_reception_iff`、`art53_compensation_venue_iff`、`art55_effective_on_date_iff` |

#### 二、《中华人民共和国国际刑事司法协助法》（`cn_09_010`）

| 模块 | 覆盖条款 | 核心要件、边界与反例证明 | 主要公开定理 |
| --- | --- | --- | --- |
| `IntlAssistanceGeneralAndOutbound` | 第 1–3、5–12、17–19 条 | 立法宗旨与七类国际刑事司法协助事项；第 3 条不违基本原则前提下的条约/协商办理；第 5 条对外联系机关与无条约外交途径兜底；第 6 条主管机关体系（明确司法部仅在移管被判刑人案件中承担相应主管机关职责）；经费保障与费用承担；第 9–10 条向外请求三步报批链与中文+被请求国官方文字双语要求；**第 11 条附条件承诺四机关分置（新增被请求国明示认可时的对外联系机关路径）**；第 17 条执行保护、第 18 条证据严格用途限定、第 19 条涉及中国公民被追诉时同步通知外交部义务。 | `art2_scope_iff`、`art3_override_iff`、`art5_channel_iff`、`art6_moj_competence_restricted_to_transfer`、`art9_outbound_chain_iff`、`art10_requires_both_chinese_and_foreign_official_text`、`art11_liaison_needs_explicit_acceptance_and_judicial_split`、`art17_execution_iff`、`art18_purpose_limitation_iff`、`art19_mfa_notice_for_prc_citizen_iff` |
| `IntlAssistanceServiceEvidenceAndWitnesses` | 第 20–32、34–38 条 | 五类司法文书送达与三项载明事项；第 22 条协助送达不代表承认外国文书效力、**出庭传票开庭前三个公历月精确边界**（`TimePeriod.Ymd.subMonthsClamped?` 证成 89–92 日变动跨度，不以 90 日近似）以及对中国公民讯问/被告人出庭传票不负协助义务（严格区分不负义务与禁止）；送达回执及无法送达例外；八类调查取证范围、九项按需载明事项、外方派员到场守法义务与证据归还保证；证人/鉴定人三种方式、六项按需事项、补助与第 36 条安全保障书面保证；第 37 条视频音频作证派员到场与违法及时制止；第 35/38 条移交在押人员协议、主管机关与本人双方同意及外国羁押折抵刑期（含未决在押人员范围边界候选）。 | `art20_outbound_service_iff`、`art22_three_calendar_months_and_citizen_exemption`、`art24_receipt_exception_iff`、`art25_investigation_iff`、`art26_needed_content_iff`、`art29_foreign_presence_iff`、`art35_inbound_detainee_iff`、`art36_requires_written_immunity_assurance`、`art37_video_halt_duty_iff`、`art38_dual_consent_credit_and_pretrial_divergence` |
| `IntlAssistancePropertyTransferAndSupplementary` | 第 39–43、45–52、55、57–62、65–70 条 | 查封扣押冻结双向请求、五项按需内容与金融机构信息强制载明、外方特殊要求由人民法院作司法决定、续请与解除冲突检测、五项累积批准条件；**第 45 条利害关系人异议双轨分流**（查控条件异议报主管机关解除 vs 案件处理异议转送请求国）与第 46 条不当查控索赔；没收返还六项按需内容、移交分享会同协商、六项累积批准要件与**第 52 条第（二）项变卖物/转移后财物除外但书**；**第 55 与 62 条移管被判刑人双向国籍资格边界及无国籍被判刑人范围外证明**；第 57–60 条移管内容、意愿核实、会同决定与双主体书面通知；**第 61 与 66 条原判国专属申诉管辖镜像对称**；第 65 条回国执行与第 67–70 条附则。 | `art39_special_req_court_decision_iff`、`art40_financial_institution_details_required`、`art41_followup_conflict_and_triggers`、`art43_five_conditions_iff`、`art45_two_track_objection_iff`、`art51_six_conditions_iff`、`art52_proceeds_exception_and_refusal_iff`、`art55_art62_nationality_symmetry_and_stateless_gap`、`art59_dual_written_notice_iff`、`art61_art66_exclusive_appeal_symmetry`、`art68_authentication_iff`、`art70_effective_date_boundary` |

### 建模边界与待法学复核事项

1. **严格区分机器证明与法学定性**：本专题在《引渡法》第 14 条第（一）项三十日离境宽限期计日口径（`d = 30` 分歧）、第 18 条三十日/四十五日补正期计日口径（`d = 30`、`d = 45` 分歧）与终止案件后强制措施解除衔接、第 27 条法院三十日补正逾期后果、《国际刑事司法协助法》第 38 条第 2 款未决在押人员外国羁押折抵以及第 55/62 条无国籍被判刑人边界六处均保留未核验候选解释或显式边界定理，不判定法定计日或节假日顺延，亦不自行定性为立法瑕疵，留待法学复核结合配套实践与双边条约区分立法技术瑕疵、待补解释空白或立法有意留白。
2. **自然月与小时期限精确计算**：凡涉及“一个月”（《引渡法》第 21 条）、“三个月”（《国际刑事司法协助法》第 22 条第 2 款）及“二十四小时”（《引渡法》第 34 条第 1 款）均直接调用 `CnLaw.Kernel.TimePeriod`，杜绝固定天数近似。
3. **组织身份与术语相对性**：凡引及最高人民法院、最高人民检察院、国家监察委员会，均经 `OrganizationReferences` 关联宪法既有 `OrgId`；《引渡法》与《国际刑事司法协助法》各自专有的“引渡条约”“刑事司法协助条约”“对外联系机关”等术语分别限定于所属模块，避免跨法混同。
4. **未重复建模既有成果**：《引渡法》第 7–9、25–26、28–29、31、36、38、40、42–43、48、52 条与《国际刑事司法协助法》第 4、13–16、33、44、53–54、56、63–64 条保持原有模块不变。

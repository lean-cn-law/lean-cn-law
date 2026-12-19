## 《中华人民共和国公司法》（2023年修订）下篇全覆盖建模：第 134–266 条

本专题在不修改任何既有语义模块与覆盖分片的前提下，于独立目录 `CnLaw/Semantics/CivilCommercial/CompanyLawPart2/` 下新增七个纯内核 Lean 4 模块，覆盖[《中华人民共和国公司法》](http://www.npc.gov.cn/npc/c2/c30834/202312/t20231229_433999.html)（`cn_03_007`，2023年12月29日第十四届全国人民代表大会常务委员会第七次会议第二次修订，2024年7月1日起施行，共 266 条）第五章第五节至第十五章尚未在覆盖分片登记的全部 130 条条款（第 134–145、147–161、163–223、225–266 条；第 146、162、224 条由既有模块 `ReductionRepurchase` 保持独立覆盖）。

全部 255 处法定引文均逐字核对自固定镜像 `lexifina/china-law@8cfb75cf` 及 `corpus/company_law.md`，未查明事实统一保留三态未决值 `FactStatus.undetermined`；全部金额与比例均以精确整数分及整数交叉相乘表达，自然月/年法定期限（3年、1年、半年、6个月、5年、2年、3年及施行日期 `2024-07-01`）统一采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历运算。

### 一、模块结构与条款覆盖总览

| 模块（`CnLaw.Semantics.CivilCommercial.CompanyLawPart2.*`） | 覆盖条款 | 核心建模内容 | 代表公开定理 |
| --- | --- | --- | --- |
| `ListedCompanyAndShareIssuance` | 第 134–145、147–156 条（22 条） | 上市公司界定、1年内超总资产30%重大资产买卖或担保2/3特别表决、独立董事与章程治理事项、审计委员会过半数前置审批、董事会秘书、关联董事回避与不足3人提交股东会、信息披露与禁止代持、控股子公司禁持母公司股份；面额股与无面额股（1/2计入注册资本）、类别股及其公开发行限制与监事/审计委员会选举同权、记名股票、禁止折价、纸面股票、授权资本制（3年精确公历与50%上限）、全体董事2/3发股表决与公开募股注册承销代收 | `art135_trigger_and_compliance_iff`、`art135_exact_thirty_percent_boundary`、`art139_two_unconflicted_directors_must_escalate`、`art144_class_share_iff`、`art152_authorized_capital_full_iff` |
| `ShareTransferAndStateInvested` | 第 157–161、163–177 条（20 条） | 股份自由转让、交易场所、背书过户与20日/5日股东名册冻结窗、公开发行前1年与董监高25%/离职半年限售（精确公历及周年届满日双候选分歧）、非公开发行公司异议股东回购（60日/90日/6个月）、财务资助禁止与员工持股计划/公司利益10%累计上限例外、公示催告、股东资格继承；国家出资公司特别法优先、出资人职责机构、党组织领导作用、国有独资公司章程、7项不可授权事项、外部董事过半数、经理兼任与外部兼职限制、审计委员会替代监事会及内控合规 | `art159_register_change_full_iff`、`art160_anniversary_boundary_disagree`、`art161_appraisal_full_iff`、`art163_financial_assistance_full_iff`、`art172_delegation_boundary_iff`、`art173_wholly_state_board_iff` |
| `DirectorsOfficersDuties` | 第 178–193 条（16 条） | 五项任职资格禁入（5年/2年/3年/3年精确公历及失信被执行人）、守法依章、忠实与勤勉义务（含事实董事规则）、六项禁止忠实违背行为、关联交易/商业机会/竞业禁止、一般公司董事会回避（与第139条跨条对照）、归入权、列席质询、对公司赔偿、股东代表诉讼与全资子公司双重代表诉讼（180日与1%门槛）、股东直接诉讼、职务侵权对外赔偿、影子指示连带责任、董事责任保险（与第188条主体范围不对称对照） | `art178_disqualification_full_iff`、`art180_fiduciary_duty_full_iff`、`cross_art139_vs_art185_proxy_asymmetry`、`art189_derivative_suit_full_iff`、`cross_art188_vs_art190_191_193_supervisor_asymmetry` |
| `CorporateBondsAndFinance` | 第 194–217 条（24 条） | 公司债券定义与公私募双轨、公开发行注册与募集办法、纸面债券、强制记名债券、持有人名册、登记结算制度、转让背书、股份有限公司可转债及持有人转股选择权、公开发行债券持有人会议及受托管理人；财会制度与年度审计、年会前20日置备、税后利润分配（先弥亏→10%法定公积金/50%封顶→任意公积金→差异化分配→库存股不分红）、违法分红退还赔偿、6个月精确公历分红期限、资本公积金来源、公积金补亏顺位与25%转增留存底线、会计师事务所聘用解聘与陈述权、禁止另立账簿及个人名义存公司资金 | `art202_convertible_bond_iff`、`art209_report_delivery_iff`、`art210_profit_distribution_iff`、`art212_dividend_deadline_full_characterization`、`art214_reserve_use_iff` |
| `MergerDivisionCapitalChanges` | 第 218–223、225–228 条（10 条） | 吸收合并与新设合并、简易合并（90%母子公司与10%小额合并，含章程排除但书不对称证明）、10日通知/30日公告/30日或45日债权人请求权、债权债务概括承继、公司分立与债务连带责任、弥补亏损简易减资（豁免个别通知但须30日公告，法定+任意公积金达50%前禁分红，含与第210条第1款口径对照）、违法减资退还恢复赔偿、增资优先权（有限公司默认有 vs 股份公司默认无精确反转）与增资缴纳准用 | `art219_para1_vs_para2_charter_override_asymmetry`、`art220_merger_procedure_full_iff`、`cross_art225_vs_art210_reserve_base_distinction`、`art226_illegal_reduction_full_iff`、`art227_llc_vs_jsc_default_inversion` |
| `DissolutionLiquidationAndForeignBranches` | 第 229–249 条（21 条） | 五类法定解散事由与10日公示、第1/2项事由未分配前2/3决议存续（有限公司全体 vs 股份公司出席表决权分母）、10%司法解散僵局、董事为法定清算义务人15日组组、法院指定清算组双轨申请、清算组七项职权、10日通知/60日公告与申报期清偿禁令、四级清偿顺位、资不抵债转破产移交、清算组成员归责标准不对称（对公司怠于履职 vs 对债权人故意/重大过失）、普通注销、简易注销（20日公告/20日申请/承诺不实连带）、强制注销（满3年精确公历/60日公告/原责任不受影响）、破产转致；外国公司分支机构设立审批、境内代表与资金、名称章程、非法人地位、守法保护及撤离清偿前禁资产出境 | `art230_continuation_iff`、`art232_liquidation_obligation_full_iff`、`art235_liquidation_notice_full_iff`、`art238_ordinary_dereliction_asymmetry`、`art240_simple_deregistration_full_iff`、`art241_three_years_full_characterization`、`art249_branch_withdrawal_iff` |
| `LegalLiabilityAndSupplementary` | 第 250–266 条（17 条） | 第 250–264 条全部行政处罚/过错推定赔偿/民事赔偿优先/刑事转致（精确整数分罚款区间与多要件触发），含第252条情节严重罚则算术倒挂断崖与第256条单纯虚假记载罚基缺口定理、第260条精确公历6个月未开业停业与歇业例外；第265条四项法定定义（含第2项控股股东恰好50%边界缺口双候选 `DisagreeOn` 证明）；第266条 `2024-07-01` 精确公历施行边界与存量出资期限过渡调整 | `art252_serious_penalty_inversion_cliff`、`art256_standalone_false_record_zero_company_fine_base`、`art260_six_month_threshold_full_characterization`、`art263_civil_priority_full`、`art265_controlling_shareholder_full_and_exact_disagreement`、`art265_exact_fifty_percent_disagree`、`art266_in_force_full_characterization` |

### 二、显性证出的规范边界、算术倒挂与双候选解释分歧（供法学复核）

以下七项发现均忠实依据现行官方成文法逐字建模并由纯内核证成，不预断最终法学定性（立法技术瑕疵 / 待补解释空白 / 立法有意留白），全部留交法学专家复核：

1. **第 252 条“情节严重”罚则算术倒挂断崖（`art252_serious_penalty_inversion_cliff`、`art252_inversion_concrete_witness`）**：第 252 条对虚假出资/未按期出资一般情形设“5万元以上20万元以下”罚款，而“情节严重的”改为“虚假出资或者未出资金额的5%以上15%以下”。全称证明：凡虚假或未出资金额不超过 333,333.33 元（`33,333,333` 分）时，情节严重的法定最高罚款上限严格低于一般情形的法定最低罚款下限（如未出资 20 万元时，情节严重最高仅罚 3 万元 < 一般情形最低 5 万元）。
2. **第 256 条清算单纯虚假记载公司比例罚基缺口（`art256_standalone_false_record_zero_company_fine_base`）**：第 256 条行为要件列举隐匿财产、虚假记载资产负债表或财产清单、未清偿债务前分配财产三类行为，但公司罚款计算基数仅写“隐匿财产或者未清偿债务前分配公司财产金额的5%以上10%以下”。当公司仅作虚假记载且无隐匿或提前分配金额时，任何正数公司罚款均无法落在法定比例区间内。
3. **第 265 条第 2 项“控股股东”恰好 50% 边界字面缺口（`art265_controlling_shareholder_full_and_exact_disagreement`、`art265_exact_fifty_percent_disagree`）**：2023 年修订将第 265 条第 2 项前段改为“超过百分之五十”，而后段仍保留“虽然低于百分之五十，但……已足以对股东会的决议产生重大影响”，导致恰好持股/出资 50% 且具重大影响的情形落入字面措辞真空。本专题并列登记严格字面读法与体系包含读法两个未核验（`.unverified`）`Interpretation.Candidate`，证出精确分歧域与 `DisagreeOn` 反例。
4. **第 160 条“一年内/半年内”周年届满日边界双候选分歧（`art160_calendar_lockup_full_and_disagreement`、`art160_anniversary_boundary_disagree`）**：公开发行前股份上市 1 年限售与董监高离职后半年限售，在恰好满 1 年或满 6 个月对应日当日是否仍受禁售限制存在含当日（对接《民法典》第 201–202 条）与不含当日两种口径；双候选均登记为 `.unverified` 并证出 `DisagreeOn`。
5. **第 139 条 vs 第 185 条关联董事回避跨条不对称（`cross_art139_vs_art185_proxy_asymmetry`）**：上市公司第 139 条明文禁止关联董事代理其他董事投票并规定过半数无关联董事出席，而一般公司第 185 条仅规定表决权不计入表决权总数且未明文禁止代理投票。
6. **第 188 条 vs 第 190、191、193 条监事主体覆盖不对称（`cross_art188_vs_art190_191_193_supervisor_asymmetry`）**：第 188 条对公司赔偿涵盖“董事、监事、高级管理人员”，而第 190 条股东直接诉讼、第 191 条对外职务侵权仅明列“董事、高级管理人员”，第 193 条责任保险仅明列“董事”。
7. **第 219 条章程但书、第 225 条 vs 第 210 条公积金基数及第 238 条清算组成员内外归责不对称**：分别证出第 219 条第 1 款无章程排除但书而第 2 款有（`art219_para1_vs_para2_charter_override_asymmetry`）、第 225 条第 3 款简易减资分红解锁计入“法定+任意公积金”达 50% 而第 210 条第 1 款仅计“法定公积金”（`cross_art225_vs_art210_reserve_base_distinction`）、第 238 条清算组成员对公司一般怠于履职即赔而对债权人须故意或重大过失方赔（`art238_ordinary_dereliction_asymmetry`）。

### 三、零冲突隔离与复核边界

- 本专题全部文件严格位于新增目录与独立分片 `data/semantic_coverage/company-law-part2.json`，不修改 `CnLaw/Semantics/CivilCommercial/Company/` 下的任何既有模块、不修改 `data/semantic_coverage/reduction-repurchase.json`，并与《公司法》上篇（第 1–133 条）的目录、模块名、覆盖分片和映射路径保持 100% 互不相交。
- 配套行政法规《国务院关于实施〈中华人民共和国公司法〉注册资本登记管理制度的规定》（2024年7月1日施行）及财政部《关于公司法、外商投资法施行后有关财务处理问题的通知》（财资〔2025〕101号）仅作背景标注，不隐性改写现行法律条文要件。

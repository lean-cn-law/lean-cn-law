## 工会法的全法结构与组织规模门槛

模块 `CnLaw.Semantics.Social.TradeUnions.TradeUnionLawFull`，命名空间 `CnLaw.Semantics.TradeUnionLawFull`。模块 `CnLaw.Semantics.Social.TradeUnions.UnionLaborLawCross`，命名空间 `CnLaw.Semantics.UnionLaborLawCross`。模块 `CnLaw.Semantics.Social.TradeUnions.UnionSupervisionFinance`，命名空间 `CnLaw.Semantics.TradeUnionSupervisionFinance`。

[《工会法》](https://www.mohrss.gov.cn/xxgk2020/fdzdgknr/zcfg/fl/202011/t20201102_394624.html)（1992 年 4 月 3 日第七届全国人民代表大会第五次会议通过，经 2001 年、2009 年、2021 年三次修正，2021 年修正文本自 2022 年 1 月 1 日起施行）共 7 章 58 条。第一章总则（第 1 至 9 条）、第二章工会组织（第 10 至 19 条）、第三章工会的权利和义务（第 20 至 35 条）、第四章基层工会组织（第 36 至 42 条）、第五章工会的经费和财产（第 43 至 49 条）、第六章法律责任（第 50 至 56 条）、第七章附则（第 57 至 58 条）。

[`TradeUnionLawFull.lean`](../../../CnLaw/Semantics/Social/TradeUnions/TradeUnionLawFull.lean) 把七章的条号区间写成可计算结构，证明条号 1 至 58 与章区间一一对应、无缺口无重叠（`articles_covered`、`chapters_contiguous`、`every_article_has_chapter`、`boundary_articles`），并把自动生成的 58 个结构骨架接入形态证明（`skeleton_endpoints`、`all_sections_single_source`、`all_sections_article_numbers`）。

### 与既有专题模块的分工

`CnLaw/Semantics/Social/TradeUnions/` 下五个模块处理具体条款，本模块补齐全法结构与其余可计算条款：

| 模块 | 处理条款 |
|---|---|
| `Committee.lean` | 第 11 条第 1 款（会员人数与建会形式） |
| `Transfer.lean` | 第 18 条第 1 款、第 52 条第 1 款（工作调动与打击报复） |
| `Funds.lean` | 第 43 条第 1 款第（一）（二）项（会费与百分之二拨缴） |
| `PaymentOrder.lean` | 第 44 条（支付令与强制执行） |
| `Remedies.lean` | 第 53 条第（一）（二）项（责令恢复工作与年收入二倍赔偿） |
| 本模块 | 第 14、16、17、18 条第 2 款、19、38、41、51、55 条及全法结构 |

这五个模块的导入情况并不相同：`Committee.lean`、`Funds.lean` 导入 `CnLaw.Kernel.Basic`，`Remedies.lean` 导入 `Std`，`Transfer.lean`、`PaymentOrder.lean` 没有导入语句。条号此前仅由文件头注释声明。本模块用骨架的款数与项数把定位钉成可核验事实：第 11 条五款且带裁量标记（`committee_module_article_shape`）、第 18 与 52 条各两款（`transfer_module_article_shape`）、第 43 条三款且第一款下五项（`funds_module_article_shape`）、第 44 条单款带裁量标记（`payment_order_module_article_shape`）、第 53 条单款下两项（`remedies_module_article_shape`）。六个被覆盖条号分处第二、五、六章（`covered_articles_chapters`）。按上述五个既有专题模块的登记范围计算，其余 52 条未计入该覆盖集合（`uncovered_article_count`）；本次新增的专题判断另列。

### 两处基数不可互换

第 11 条的门槛基数是**会员人数**（二十五人），第 14 条的门槛基数是**职工人数**（二百人）。会员是职工中自愿加入的部分，职工二百人并不推出会员二十五人；第 14 条的原文是"职工二百人以上的企业、事业单位、社会组织的**工会**，可以设专职工会主席"，前提是该单位已建立工会，未建会时该条不适用。

因此"职工二百人、会员二十四人"这一组合同时成立：第 14 条的规模条件满足，第 11 条的"应当建立基层工会委员会"义务却未触发（`two_hundred_staff_twenty_four_members`、`member_base_is_not_staff_base`）。第 11 条以独立常数 `committeeMemberThreshold`（25）对实际输出 `committeeOutput` 计算，并证明对任意 `n` 的全称等价：必设当且仅当 `n ≥ 25`（`committee_output_required_iff`、`committee_required_iff`），可选当且仅当 `n < 25`（`committee_output_optional_iff`、`committee_optional_iff`）。因此二十六人也必然归入必设（`committee_required_at_26`、`committee_not_optional_at_26`）；两个分支互斥且穷尽（`committee_regime_exhaustive`、`committee_regime_exclusive`），二十四人不触发义务（`committee_not_required_at_24`）而在可选区间内（`committee_optional_at_24`），二十五人触发（`committee_required_at_25`）。可选只表示不足二十五人时法条给的是"可以单独建立、可以联合建立、也可以选举组织员一人"三种并列选择，不是义务，也不是不得组建。第 14 条的"可以"是授权而非义务；全称刻画表明对任意职工人数和建会状态，成立当且仅当已建会且职工数达到二百人（`full_time_chair_allowed_iff`），二百零一人仍然达标（`chair_at_201`）；一百九十九人不满足规模条件（`chair_not_at_199`），未建会时规模再大也不触发（`chair_requires_union`）。

### 任期、提议与罢免的门槛算术

第 16 条的任期是**枚举**而非区间：基层工会委员会每届三年或者五年（`grassroots_terms_are_two`），四年不是法定任期（`grassroots_term_four_not_listed`）；地方总工会与产业工会每届五年（`higher_term_is_five`），该数值恰是基层可选任期之一（`higher_term_is_a_grassroots_option`），两处重合不构成冲突。

第 17 条给临时会员大会或会员代表大会设了两条并列的提议路径：基层工会委员会本身，或者"三分之一以上的工会会员"。本模块只对会员提议这一支建模：该门槛含本数，故为向上取整（`proposalThreshold`）——三人时一人即可（`proposal_at_3`），四人时需两人（`proposal_at_4`），一百人时需三十四人（`proposal_at_100`）。门槛确实够三分之一（`proposal_threshold_suffices`），且是最小的——再少一人即不足（`proposal_threshold_tight`）；会员总数恰为三的倍数时整除（`proposal_threshold_exact_on_multiples`）。委员会提议是独立路径，不受会员人数门槛约束。

第 18 条第 2 款"过半数通过"不含半数本身，门槛为半数加一（`recallThreshold`）：一人时需一人（`recall_at_1`），两人时需两人（`recall_at_2`），一百人时需五十一人（`recall_at_100`）。门槛确为过半（`recall_is_strict_majority`）且最小（`recall_is_minimal`）。

### 第 19 条：延长起算日的两种口径

第 19 条对专职与非专职人员给了两种表述：专职"延长期限相当于其任职期间"，非专职"自动延长至任期期满"。法条只写"自任职之日起"，未写延长期限的起算日；最高人民法院《关于在民事审判工作中适用〈中华人民共和国工会法〉若干问题的解释》（法释〔2003〕11 号，法释〔2020〕17 号修正，修正文本自 2021-01-01 施行）第二条把专职分支的起算日补为"自上述人员工会职务任职期限届满之日起计算"，延长的期限等于其任职期间。

本模块并列两种口径。**口径 A（法条字面）** 把延长期限接续任职之日尚未履行的合同期限，终点为原合同剩余加实际任职期间（`fullTimeExtendedTerm`），净增恰为实际任职期间（`full_time_net_increase`）。**口径 B（司法解释第二条）** 自任职期限届满日起算，候选终点为任期剩余加实际任职期间，实际终点按本模块的 `if` 以 `max` 取不缩短原合同的下限（`judicialExtendedTerm`、`judicial_never_shortens`、`judicial_preserves_long_contract`）；当 `c ≤ t + s` 时，净增为届满日加任职期间再减原合同剩余（`judicial_net_increase`），当 `c > t + s` 时净增为零。其中"不缩短原合同"的 `max` 保底是**模型选择**，不是司法解释第二条的明文；该条只写"自任职期限届满之日起计算，延长的期限等于其工会职务任职的期间"。

设原合同剩余 `c`、任期剩余 `t`、实际任职 `s`，同以任职之日为零点。在无除外事由且 `c ≤ t + s` 时，两口径净增之差按有符号整数恰为 `t - c`，即"任期届满日与原合同到期日之差"（`bases_differ_by_term_gap`），该差在 `t < c` 时为负：原合同余 60 个月、任期余 36 个月、任满 36 个月时，口径 A 净增 36 个月（总期限 96 个月），口径 B 净增 12 个月（总期限 72 个月），有符号差为 −24（`bases_signed_gap_is_negative_on_long_contract`）。若 `c > t + s`，口径 B 按模型设定保留原合同期限，净增为零，有符号差（B−A）为 `−s`（`judicial_preserves_long_contract`、`bases_gap_when_floor_applies`）；见证 `(c,t,s)=(100,36,36)` 时，口径 B 终点为 100、净增为 0，口径 A 净增为 36，差为 −36（`bases_gap_floor_witness`）。因此无条件套用 `t−c` 会得到 −64，不能代表该分支的有符号差额。`Nat` 上只另证正部等于 `t - c` 的截断值（`bases_positive_gap_eq_term_gap`），不能读成有符号差额。原合同余 12 个月、任期 36 个月、任满 36 个月且无除外事由时，口径 A 净增 36 个月（总期限 48 个月），口径 B 净增 60 个月（总期限 72 个月），终点分别为第 48 与第 72 个月（`bases_diverge_on_same_facts`、`ends_differ_on_same_facts`）。两者相等当且仅当原合同剩余恰等于任期剩余，即合同到期日与任职届满日重合（`net_increases_agree_iff`，须保留前提 `c ≤ t + s`）。

非专职分支的完整刻画是：原合同剩余短于任期时延至任期期满（`part_time_extends_when_shorter`），否则保持原期限（`part_time_keeps_when_longer`），任何情形下延后期限都不早于原期限（`part_time_never_shortens`）；同一组事实下专职（口径 B）与非专职的终止时点也不同（`full_time_and_part_time_ends_differ_on_same_facts`）。但书另设两类除外事由——任职期间个人严重过失、达到法定退休年龄（`ExtensionExclusion`）——有除外事由时三种算法算出的延长都不生效，合同期限停在任职之日的剩余月数（`exclusion_blocks_extension`、`exclusion_overrides_both_bases`）。第 19 条语料本身未写起算日，司法解释口径与法条字面读法的差异按两口径并列呈现并登记为待复核事项（待补解释空白），不登记为立法缺陷。

### 与《劳动法》的联动（限条文介入类型）

《劳动法》（1994 年通过，2018 年修正）全文 107 条，其中提及工会的共 8 条：第 7、27、30、33、41、80、81、88 条。与本法比对后，本模块把结论限定在**条文介入类型、条件、权限与义务**层面，不主张相同权利覆盖，也不主张全法主体包含（`CnLaw/Semantics/Social/TradeUnions/UnionLaborLawCross.lean`）。

**共同适用域内的工资来源条件。** 两法的主体表述与单位范围并不相同，本模块不比较两法全法主体范围。在两法共同适用的劳动者域内，工会法第 3 条第 1 款比劳动法第 7 条多出"以工资收入为主要生活来源"的限定：共同域内工会法资格等价于劳动者前提加工资来源条件（`wage_source_is_the_only_difference_on_common_domain`、`union_eligible_iff_wage_source_on_common_domain`），满足者必是劳动法意义上的适格劳动者（`union_eligible_implies_labor_on_common_domain`）；仅有劳动者身份而不满足工资来源条件的人落入不了工会法第 3 条的资格（`labor_eligibility_alone_insufficient_on_common_domain`）。

**第 22 条两款与劳动法第 30 条是不同介入类型的分配。**

| 介入类型 | 《劳动法》第 30 条 | 《工会法》第 22 条第 1 款 | 《工会法》第 22 条第 2 款 | 核验定理 |
|---|---|---|---|---|
| 认为不适当而提出意见 | 解除劳动合同时有 | 处分职工时有；单方解除是否属"处分"为解释选择 | 无 | `termination_advice_gap_when_not_sanction`、`termination_advice_overlap_under_sanction_reading`、`reprimand_advice_union_only`、`advice_clause_alone_leaves_termination_open` |
| 事先将理由通知工会 | 无 | 无 | 单方解除时用人单位应当 | `prior_notice_is_union_only`、`prior_notice_independent_of_re_research_demand`、`notice_clause_alone_leaves_reprimand_open` |
| 认为违法违约而要求重新研究（重新处理） | 用人单位实际违法违约时有"要求重新处理"权 | 无 | 工会认为违法违约时有重新研究处理要求 | `violation_view_alone_does_not_trigger_written_reply`、`labor_rehandle_without_written_reply_duty` |
| 研究工会意见并书面通知处理结果 | 无 | 无 | 工会要求重新研究处理时用人单位应当 | `reply_duty_only_in_union_law`、`written_reply_duty_requires_demand`、`demand_without_violation_view_leaves_no_written_reply` |

关键区分：在"单方解除不属于处分"的解释下，劳动法第 30 条的意见权为真，而工会法第 22 条第 1 款的**同种意见权**为假（`termination_advice_gap_when_not_sanction`）；只有把单方解除解释为"处分"时两法对解除的意见权才重合（`termination_advice_overlap_under_sanction_reading`）。工会法第 22 条两款的析取只表明"对任一处置至少有一种法定介入类型"（`union_art22_intervention_types`），并不构成同种意见权覆盖（`disjunction_is_not_same_kind_advice`）。事先通知义务以单方解除为条件，不以工会要求重新研究为前提；书面答复义务则须工会认为违法违约**并且**要求重新研究处理才发生（`prior_notice_independent_of_re_research_demand`、`violation_view_alone_does_not_trigger_written_reply`、`written_reply_duty_requires_demand`）。对不解除合同的处分，工会法第 22 条第 1 款有意见权而劳动法第 30 条没有（`reprimand_advice_union_only`）。

**程序时点不能表述为"只在劳动法一侧"。** 延长工作时间上，劳动法第 41 条的事前协商与工会法第 39 条第 1 款"召开会议讨论有关工资、福利、劳动安全卫生、**工作时间**……等涉及职工切身利益的问题，必须有工会代表参加"并存（`working_hours_has_prior_procedures_in_both_laws`）。第 39 条的会议参与以会议召开为条件，不以侵权发生为前提：同一组"开会讨论工作时间、尚无侵权"的事实下，第 23 条的事后交涉不成立而第 39 条的参与要求成立（`art39_participation_without_violation`）。工会法第 23 条以"违反劳动法律法规规定……侵犯职工劳动权益情形"为前提，属事后交涉（`art23_requires_violation_and_is_after_the_fact`、`union_remedy_is_after_the_fact`），它不排除第 39 条；劳动法第 27 条裁员提前三十日说明情况并听取意见、第 41 条延长工时协商均为事前程序（`laborProcedureTiming`）。

**回落劳动法的两处空白。** 未建立工会时集体合同的签订主体（劳动法第 33 条第 2 款；工会法第 21 条第 2 款只规定工会代表职工签订，`no_union_falls_back_to_labor`）；劳动争议调解委员会的组成与主任（劳动法第 80 条第 1 款要求职工代表、用人单位代表和工会代表三方组成且主任由工会代表担任，工会法第 29 条第 1 款只写"工会参加企业的劳动争议调解工作"，`union_clause_alone_insufficient`）。

### 监督与经费

`UnionSupervisionFinance.lean`：第 20 条的纠正权以存在违反职工代表大会制度为前提（`no_violation_no_correction_right`），第二款的办理义务以法律、法规有规定为前提，法律未规定时不施加义务（`no_statute_no_duty`）。第 24 条的"同时设计、同时施工、同时投产使用"三环节缺一不可（`missing_link_fails`），且对工会意见的回应要求书面通知；第 25 条只要求"及时研究答复"，书面义务不见于该条（`written_notice_only_in_art24`），但危及职工生命安全时义务升为"必须及时作出处理决定"（`imminent_danger_imposes_stronger_duty`）。第 43 条的五项经费来源构成穷尽列举（`funding_sources_exhaustive`），税前列支只适用于用人单位按工资总额百分之二拨缴的部分（`pre_tax_only_for_employer_contribution`、`preTaxDeductible_iff`）；这里限于已核定属于企业、事业单位或社会组织的场景，未对机关等其他主体作全量主体判断，也不裁断其他税法依据。第 45 条的经费独立、预算、决算、经费审查委员会四要件缺一不可（`missing_any_requirement_unlawful`）。第 47 条的侵占、挪用、任意调拨三类禁止构成穷尽列举（`interference_types_exhaustive`）。

### 跨条援引与其余可计算条款

第 51 条援引第 3 条（参加和组织工会的权利）与第 12 条（建立须报上级批准、上级工会可派员帮助指导），第 38 条援引第 36、37 条，第 55 条援引第 47 条（经费和财产不得侵占、挪用、任意调拨）。援引核验不再只查"第 47 条属于第五章"这类删除援引仍成立的章属断言：`art51_citation_verified`、`art38_citation_verified`、`art55_citation_verified` 把四项合并核验——（1）援引清单（`art51Cited = [3, 12]`、`art38Cited = [36, 37]`、`art55Cited = [47]`）；（2）登记记录取出的被援引条号与援引清单一致；（3）援引条自身的语料节录中确实出现被援引条号的文字标记（如第 55 条节录"违反本法第四十七条规定"）；（4）被援引条在生成的条文骨架中存在、确属登记的章，且 `chapterOf` 章属一致。删去援引清单中的任一条号或改动节录，命题即不再成立。第 19 条的保护与第 53 条的救济分处第二章与第六章（`protection_and_remedy_in_different_chapters`）。

第 41 条第 2 款允许基层工会非专职委员每月占用生产或者工作时间从事工会工作不超过三个工作日（`three_days_within`），四个工作日越界（`four_days_beyond`）。第 58 条明定本法自公布之日起施行、1950 年 6 月 29 日中央人民政府颁布的《工会法》同时废止（`prior_law_predates_current`）；第 57 条把机关工会的实施办法授权给中华全国总工会会同有关国家机关制定（`agency_union_rules_delegated`）。

是否成立工会、会员名册、工资总额、任职期间起止、何为"无正当理由"与"情节严重"，均由外部核定，不在本模块建模。

### 法源与逐规则模型登记

本专题已不再使用"单一 `statuteText` + 一个 `moduleJudgments` 元组 + 一个 `statuteModel`"的登记方式：那种写法把多项判断挂在同一法源（工会法第 22 条第 1 款、第 19 条第 1 款、第 20 条第 1 款）下，劳动法条文、司法解释条文与工会法其他款次无法回溯。现在**每条实质规则各自登记为独立的 `LegalModel`**（`@[legal_model]`），每项登记自带主法源原文、版本日期、解释方法、结论、适用域与外部事实；跨款或跨条的组合规则另列 `supporting` 辅助法源并注明角色。全法章条结构、骨架清单与专题覆盖索引等文本结构登记性事实标为 `@[legal_auxiliary]`，不冒充单一条文的法律判断。下表列出各模块每条规则的主法源（辅助法源见源码 `supporting`）。

| 模块 | 法源编号 | 版本 | 逐规则登记的主法源条文 |
|---|---|---|---|
| `TradeUnionLawFull.lean` | `cn_06_006` | 2021-12-24 | 第 11 条第 1 款（`committeeOutputModel`、`committeeRequiredModel`、`committeeOptionalModel`）；第 14 条第 1 款（`fullTimeChairStaffThresholdModel`、`fullTimeChairAllowedModel`）；第 16 条第 1 款（`grassrootsTermListedModel`、`higherTermYearsModel`）；第 17 条第 1 款（`proposalThresholdModel`）；第 18 条第 2 款（`recallThresholdModel`）；第 19 条第 1 款（`fullTimeExtendedTermModel`、`partTimeExtendedTermModel`、`termUnderArticle19Model`）；第 38 条第 1 款（`art38CitedModel`）；第 41 条第 2 款（`committeeLeaveDaysPerMonthModel`、`withinCommitteeLeaveModel`）；第 51 条第 1 款（`art51CitedModel`）；第 55 条第 1 款（`art55CitedModel`）；第 58 条第 1 款（`effectiveDateModel`、`repealedPriorLawDateModel`） |
| `TradeUnionLawFull.lean`（司法解释口径） | `trade_union_law_interp` | 2020-12-29（2021-01-01 施行） | 最高人民法院法释〔2003〕11 号（法释〔2020〕17 号修正）第 2 条第 1 款（`judicialExtendedTermModel`；辅助法源为工会法第 19 条第 1 款，角色为被解释条文；`max` 保底注为模型选择而非解释明文） |
| `UnionLaborLawCross.lean` | `cn_06_006` | 2021-12-24 | 第 3 条第 1 款（`unionWageSourceModel`、`unionArt3EligibleModel`）；第 21 条第 2 款（`unionHasBargainPartyModel`）；第 22 条第 1 款（`unionArt22Para1AdviceRightModel`）；第 22 条第 2 款（`employerArt22PriorNoticeDutyModel`、`unionArt22ReResearchBasisModel`、`employerArt22WrittenReplyDutyModel`）；第 23 条第 1 款（`unionArt23RemedyTimingModel`、`unionArt23RemedyAppliesModel`）；第 29 条第 1 款（`unionArt29MediationParticipationModel`）；第 39 条第 1 款（`unionArt39MeetingParticipationModel`） |
| `UnionLaborLawCross.lean`（劳动法一侧） | `labor_law` | 2018-12-29 | 第 7 条第 1 款（`laborArt7EligibleModel`）；第 27 条第 1 款（`laborProcedureTimingModel`，辅助法源第 41 条第 1 款）；第 30 条第 1 款（`laborArt30AdviceRightModel`、`employerArt30PriorNoticeDutyModel`、`laborArt30ReHandleRightModel`、`employerArt30WrittenReplyDutyModel`）；第 33 条第 2 款（`laborHasBargainPartyModel`）；第 80 条第 1 款（`laborCommitteeLawfulModel`） |
| `UnionSupervisionFinance.lean` | `cn_06_006` | 2021-12-24 | 第 20 条第 1 款（`correctionRightAppliesModel`）；第 20 条第 2 款（`statutoryReviewCompliantModel`）；第 24 条第 1 款（`threeSimultaneousMetModel`、`art24RequiresWrittenNoticeModel`）；第 25 条第 1 款（`employerDutyModel`、`art25Para1RequiresWrittenNoticeModel`、`dutyStrengthModel`）；第 43 条第 2 款（`preTaxDeductibleModel`，辅助法源第 43 条第 1 款）；第 45 条第 1 款（`fundGovernanceLawfulModel`，辅助法源第 45 条第 2 款）；第 43 条第 3 款（`dispositionLawfulModel`，辅助法源第 47 条第 1 款） |

法源编号取自仓库 `reports/national_300_skeleton_index.json` 的 `law_id` 与 `corpus/manifest.json` 的语料编号（`labor_law`、`trade_union_law_interp`）。版本日期取该模块建模所依据的修正文本日期；引文逐字取自 `corpus/` 对应语料。本表只覆盖本专题本轮登记的 `LegalModel`；其他法规未登记为本模块法源的，仍按各自专题文档。

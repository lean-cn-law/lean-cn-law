## 《中华人民共和国公司法》第一章至第五章第四节实质语义映射（第 1–115、117–133 条）

- **法律标识与版本**：《中华人民共和国公司法》（`cn_03_007`，2023 年 12 月 29 日第十四届全国人民代表大会常务委员会第七次会议第二次修订，2024 年 7 月 1 日起施行，版别键 `2023-12-29`）。
- **覆盖范围**：补齐第一章总则、第二章公司登记、第三章有限责任公司的设立和组织机构、第四章有限责任公司的股权转让、第五章第一节至第四节股份有限公司的设立和治理机构共 **132 条**未建模条文（第 1–115、117–133 条；第 116 条已由既有模块 `CnLaw/Semantics/CivilCommercial/Company/ReductionRepurchase.lean` 覆盖登记）。
- **共用约定与边界**：全部未查明事实保持 `Organization.FactStatus.undetermined` 不塌缩为否定；全部公历日数、自然月与自然年期限基于 `CnLaw.TimePeriod.Ymd`（`addMonthsClamped?`、`addYearsClamped?`、`addYearsInclusive?`）失败关闭计算；全部金额与比例使用精确整数分额与交叉相乘。

### 模块与条款总览

| 语义模块 | 覆盖条款 | 核心建模内容与代表定理 |
|---|---|---|
| `CnLaw/Semantics/CivilCommercial/CompanyLawGeneralAndGovernance/Common.lean` | 共用辅助原语 | `fsImplies`、`fsAny`、强 Kleene 三值双向充要引理、`calendarDaysBetween?`、`withinCalendarDays`、`meetsAdvanceNoticeDays`、`withinCalendarMonths`、`withinCalendarYears`、`withinCalendarYearsInclusive`、`meetsAdvanceNoticeDays_exact_disagreement_iff` |
| `CnLaw/Semantics/CivilCommercial/CompanyLawGeneralAndGovernance/GeneralProvisions.lean` | 第 1–28 条（28 条） | 企业法人与有限责任、章程名称住所、法定代表人 30 日补选与善意相对人保护、形式变更与子分公司、第 15 条关联担保回避表决及全员关联僵局（`art15_all_interested_recusal_deadlock`）、职工民主管理与社会责任、第 23 条纵向/横向人格否认及一人公司举证倒置（`art23_veil_piercing_iff`）、第 24–28 条决议无效/可撤销（60 日/1 年双期间及轻微瑕疵但书不豁免内容违章 `art26_minor_defect_does_not_excuse_charter_content_violation`）/不成立与善意相对人保护 |
| `CnLaw/Semantics/CivilCommercial/CompanyLawGeneralAndGovernance/Registration.lean` | 第 29–41 条（13 条） | 设立登记前置审批与一次性告知补正、分类登记、六项登记事项与公示、营业执照签发成立日及电子纸质同等效力、变更登记对抗善意相对人、第 35 条第 3 款变更法定代表人由变更后法定代表人签署（`art35_change_filing_iff`）、换照注销、欺诈登记撤销及第 40 条四类公示义务 |
| `CnLaw/Semantics/CivilCommercial/CompanyLawGeneralAndGovernance/LlcFormation.lean` | 第 42–57 条（16 条） | 1–50 名股东边界（`art42_boundary_counts`）、设立协议与四款设立责任、章程八项必备条款、第 47 条五年认缴期限（`Ymd.addYearsClamped?` 闰日截断与起算当日含/不含双候选精确分歧 `art47_calendar_leap_day_and_candidate_disagreement`、`art47_candidates_exact_disagreement_iff`）、非货币出资评估、设立连带责任、董事会核查催缴、第 52 条股东失权（≥60 日宽限期、通知发出生效、6 个月处置期与接到通知 30 日起诉 `art52_forfeiture_iff`）、抽逃出资、第 54 条加速到期、出资证明书、股东名册与第 57 条有限公司股东查阅复制权及全资子公司穿透（`art57_inspection_right_iff`） |
| `CnLaw/Semantics/CivilCommercial/CompanyLawGeneralAndGovernance/LlcGovernance.lean` | 第 58–83 条（26 条） | 股东会九项职权/授权发债/全体书面一致免开会、一人公司不设股东会、首次股东会、临时会 1/10 表决权/1/3 董事/监事会触发、三级召集主持顺位、第 64 条 15 日前通知双候选精确分歧（`art64_15day_candidates_exact_disagreement_iff`、`art64_15day_candidates_disagree_witness`）、普通决议过半数与特别决议 2/3、董事会 ≥3 人与 300 人职工董事、第 69 条审计委员会、董事 3 年上限任期（对比第 77 条监事固定 3 年 `art70_vs_art77_term_asymmetry`）、无因提前解任赔偿、董事会双过半一人一票、任意设经理、小规模公司单名董事、监事会 ≥3 人且职工代表 ≥1/3 及第 83 条小规模有限公司全体股东一致同意不设监事 |
| `CnLaw/Semantics/CivilCommercial/CompanyLawGeneralAndGovernance/LlcEquityTransfer.lean` | 第 84–90 条（7 条） | 第 84 条内部自由转让与对外书面通知 30 日优先购买权视为放弃、第 85 条强制执行满 20 日视为放弃（跨条对比 `art84_vs_art85_preemption_period_asymmetry`）、第 86 条记载于股东名册起主张行权、第 87 条股权转让修章免股东会表决、第 88 条未届期转让补充责任与逾期/低估转让连带责任及善意受让人免责（`art88_transfer_contribution_liability_iff`）、第 89 条异议股东回购与控股股东压迫回购及 60/90 日与 6 个月处置期、第 90 条自然人股东资格继承 |
| `CnLaw/Semantics/CivilCommercial/CompanyLawGeneralAndGovernance/JscFormation.lean` | 第 91–110 条（20 条） | 发起设立与募集设立、第 92 条 1–200 名发起人且半数以上境内住所（`art92_promoter_boundaries`）、强制发起人协议、章程十三项必备条款、缴足前禁止募集、第 97 条募集设立发起人 35% 认购下限（`art97_35pct_exact_boundaries`）、成立前全额实缴与连带责任、公开募集招股书与验资、股东名册、成立大会（30 日召开、15 日通知、过半数出席及出席过半数通过）、退还股款加息与不得抽回股本例外、会后 30 日登记、第 108 条股改折股不高于净资产、文件置备及第 110 条股份公司 180 日+3% 会计账簿凭证查阅门槛（`art110_jsc_inspection_iff`） |
| `CnLaw/Semantics/CivilCommercial/CompanyLawGeneralAndGovernance/JscGovernance.lean` | 第 111–115、117–133 条（22 条） | 股份公司股东会职权与一人股份公司准用、第 113 条 2 个月临时股东会六项情形、第 114 条连续 90 日 10% 股东自行召集与 10 日书面答复、第 115 条 20 日/15 日通知（双候选精确分歧 `art115_20day_candidates_exact_disagreement_iff`、`art115_20day_candidates_disagree_witness`）与 1% 股东 10 日前临时提案（禁止提高比例）、累积投票制、代理委托书、会议记录、董事会准用、第 121 条股份公司审计委员会 ≥3 人且过半数非执行独立、董事长选举、每年至少两次董事会与 10 日前通知、过半数出席与通过、异议记入记录免责、第 126 条必设经理（对比第 74 条 `art74_vs_art126_manager_mandatory_asymmetry`）、小规模单名董事、薪酬披露、股份公司监事会每 6 个月至少一次会议与第 133 条小规模股份公司仅限单名监事（对比第 83 条 `art83_vs_art133_zero_supervisor_asymmetry`） |

### 关键跨条文对照与待复核边界

1. **第 15 条第 3 款全员关联担保回避僵局（解释空白 / 配套司法解释衔接线索）**：`art15_all_interested_recusal_deadlock` 证成当出席股东全部为利害关系股东（非关联出席表决权为 0）时，字面“出席会议的其他股东所持表决权过半数”在合法计票范围内恒不成立；实务须结合《民法典》担保制度司法解释第 10 条等配套规范认定。
2. **第 47 条第 1 款 5 年出资期限、第 64 条 15 日前通知与第 115 条 20 日前通知计日口径（待复核解释空白）**：三处均以 `.unverified` 状态并列建模双候选 `Interpretation.Candidate` 并证成精确分歧域与非空 `DisagreeOn` 见证，交由法学与公司登记实务复核。
3. **有限公司与股份公司四项结构性制度差异（立法有意制度设计 `constructiveLeave`）**：`art70_vs_art77_term_asymmetry`（董事任期不超 3 年 vs 监事固定 3 年）、`art74_vs_art126_manager_mandatory_asymmetry`（有限公司任意设经理 vs 股份公司必设经理）、`art83_vs_art133_zero_supervisor_asymmetry`（小规模有限公司可一致同意不设监事 vs 小规模股份公司仅可设 1 名监事）、`art84_vs_art85_preemption_period_asymmetry`（意定对外转让 30 日 vs 法院强制执行 20 日）。

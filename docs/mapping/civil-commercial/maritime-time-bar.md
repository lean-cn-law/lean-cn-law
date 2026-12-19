## 《海商法》第十四章时效：期间类型、90 日追偿与双上限

第十四章「时效」（第二百八十三至二百九十四条，12 条）落地 `MaritimeTimeBar.lean`（44 条定理），覆盖第二百八十三条至第二百九十四条全部条文。期间计算复用 `MaritimeCore.lean` 的 `periodElapsed`；一年按 365 日、六个月按 180 日换算为日数，属建模口径。

### 期间类型 × 起算点（第二百八十三至二百九十二条）

第二百八十三条以 `DisputeForum` 枚举诉讼与仲裁，`disputeForumPermitted` 对两者均许可（`dispute_forum_permitted_both`）。其余各条的期间以 `TimeBar` 承载——「请求权类别 × 起算点」二元组，期间长度由 `timeBarYears` 给出，起算点由 `AccrualPoint` 封闭枚举、`timeBarOf` 对号入座：

| 请求权类别 | 期间 | 起算点 | 条号 |
|---|---|---|---|
| 海上货物运输赔偿（对承运人、实际承运人） | 1 年 | 货物交付或者应当交付之日 | 284 第一款 |
| 海上货物运输赔偿（对托运人、收货人、运输单证持有人） | 1 年 | 知道或者应当知道权利被侵害之日 | 284 第一款 |
| 海上旅客运输赔偿 | 2 年 | 应当离船之日（死亡）、离船或者应当离船之日（人身伤害、行李） | 285 |
| 租船合同 | 2 年 | 知道或者应当知道权利被侵害之日 | 286 |
| 海上拖航合同 | 1 年 | 知道或者应当知道权利被侵害之日 | 287 |
| 船舶碰撞 | 2 年 | 碰撞事故发生之日 | 288 第一款 |
| 船舶碰撞追偿 | 1 年 | 连带支付损害赔偿之日 | 288 第二款 |
| 海难救助 | 2 年 | 救助作业终止之日 | 289 |
| 共同海损分摊 | 1 年 | 共同海损理算结束之日 | 290 |
| 海上保险赔偿 | 2 年 | 知道或者应当知道海上保险事故发生之日 | 291 |
| 船舶油污损害 | 3 年 | 损害发生之日 | 292 |

十条期间分别以 `cargo_bar_one_year`、`passenger_bar_two_years`、`charter_bar_two_years`、`towage_bar_one_year`、`collision_bar_two_years`、`collision_recourse_bar_one_year`、`salvage_bar_two_years`、`general_average_bar_one_year`、`marine_insurance_bar_two_years`、`oil_pollution_bar_three_years` 证成。货物运输的两类相对人以 `cargoClaimTimeBar` 的布尔参数区分（`cargo_against_carrier_accrual`、`cargo_against_other_side_accrual`）。届满判据 `barredOn_iff_period_elapsed` 证明「某日已过时效」当且仅当起算日加期间不迟于该日。

### 90 日追偿时效（第二百八十四条第二款）

`cargoRecourseTriggered` 记录两项触发条件：前款时效已经届满，或者至届满不足九十日；`cargoRecourseExpiry` 把届满日定在「解决原赔偿请求之日 + 90 日」。`cargo_recourse_triggered_of_expired` 证成已届满必然触发；`cargo_recourse_not_triggered_when_ample` 证成未届满且剩余不少于九十日时不触发；`recourse_extends_beyond_ordinary_expiry` 证成剩余不足九十日时追偿时效的届满日晚于原时效届满日，追偿请求人获得完整九十日；`ninety_days_shorter_than_cargo_year` 证成 90 日短于货物运输普通时效的一年（90 < 365）。

### 双上限（第二百八十五条 3 年、第二百九十条 6 年、第二百九十二条 6 年）

三类情形统一取 `min 普通期间届满日 最长上限届满日`：

- **旅客死亡（第 285 条第一项）**：`passengerDeathExpiry` 区分死亡是否发生在运输期间。发生在运输期间的自应当离船之日起二年（`passenger_death_during_carriage`）；因运输期间内伤害离船后死亡的，取自死亡之日起二年与自离船之日起三年的较早者（`passenger_death_after_disembark_cap`、`passenger_death_cap_prevails`）。人身伤害与行李请求自离船或者应当离船之日起二年（`passenger_injury_baggage_from_disembark`）。
- **共同海损分摊（第 290 条）**：`generalAverageExpiry = min（理算结束 + 1 年）（航程终止 + 6 年）`；`general_average_expiry_le_six_year_cap` 证成六年上限，`general_average_cap_prevails` 与 `general_average_ordinary_prevails` 分别证成「普通期间越过上限时上限优先」与「普通期间未越过上限时普通期间优先」。
- **船舶油污损害（第 292 条）**：`oilPollutionExpiry = min（损害发生 + 3 年）（事故发生 + 6 年）`；`oil_pollution_expiry_le_six_year_cap`、`oil_pollution_cap_prevails`、`oil_pollution_ordinary_prevails` 给出同样的两种优先情形。

即最长上限并非独立起算的另一段时效，而是对普通时效的封顶：两者先届满者优先。

### 中止与中断（第二百九十三、二百九十四条）

- **中止（第 293 条）**：`inFinalSixMonths` 只在届满前六个月内为真，取 `today < expiry` 且 `expiry ≤ today + 180`（届满日前 180 日至前一日）；`suspensionApplies` 要求同时在该窗口内并存在不可抗力或者其他障碍（`suspension_only_in_final_six_months`、`suspension_not_applied_before_final_six_months`、`suspension_only_before_expiry`、`suspension_not_applied_at_or_after_expiry`）。届满日当日 `periodElapsed` 已判届满，故`timeBarExpired` 与 `suspensionApplies` 互斥（`expired_and_suspended_disjoint`）；货物运输一年时效的边界回归 `cargo_two_hundred_ninety_three_boundary_regression` 固定：第 364 日未届满且可中止、第 365 日已届满且不得中止、第 366 日已届满且不得中止。`suspendedExpiry` 把届满日重设为原因消除之日加 180 日（`suspension_full_six_months_boundary`）。
- **中断（第 294 条）**：`InterruptionGround` 枚举提出履行请求、提起诉讼、申请仲裁、被请求人同意履行义务四项一般事由，另加申请扣船这一海事特别事由（`interruption_ground_count`、`arrest_application_is_interruption_ground`）。`interruptionStartDay` 对扣船取申请扣船之日（`arrest_interrupts_on_application_date`）；`restartDay` 对诉讼、仲裁与扣船程序取程序终结日，其余取中断日（`suit_restarts_after_procedure_end`）；`interruptionExpiry` 从重新起算日加回完整期间（`interruption_restart_gives_full_period`）。
- **与《民法典》第 194、195 条的差异**：中止「原因消除之日起满六个月届满」与《民法典》第 194 条第二款一致；但本章中止原因只以「不可抗力或者其他障碍」概括，未列举第 194 条的具体情形。中断事由正面列举四项，没有《民法典》第 195 条「与提起诉讼或者申请仲裁具有同等效力的其他情形」的兜底项，另以第二款把申请扣船列为中断事由并明确自申请之日起中断。对照条文不入本模块法源登记。另衔接 `MaritimeCore.lean` 登记的第 28 条第二款：船舶优先权的一年期限不得中止或者中断，是第十四章中止中断的特别例外。

### 时效的效力与解释空白

第十四章只规定期间、起算、中止与中断，未规定时效届满后实体请求权是否消灭，也未如《民法典》第 192 条那样规定届满产生抗辩权。`timeBarExpired` 只记录「期间已届满」这一事实（`time_bar_expired_iff`），不把届满等同于请求权消灭；效力问题登记为法源解释空白，留待《民法典》一般规则与司法解释填补。

其他建模边界：期间以「日」为单位的 Nat 计算，不处理闰年与大小月；「知道或者应当知道」「不可抗力或者其他障碍」「有关程序终结」「解决原赔偿请求」等属外部认定的事实，以 Bool 或日期参数承载；第 288 条第三款对第 179 条请求权的准用只作覆盖登记，不展开第 179 条的责任构成。第 285 条三年上限只适用于「因运输期间内的伤害而导致旅客离船后死亡」的分支。

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeTimeBar.lean` | `maritime_law` | 2025-10-28 | 第 283 至 294 条 | 44 |

主法源取第二百八十四条（货物运输一年时效与 90 日追偿）；其余十一条以 `relatedProvision` 登记于 `statuteModel.supporting`；`moduleJudgments` 登记 24 项实质判断（全部 24 个实质 `@[legal_model]` 定义均在元组中），模型值即该元组，故法源与判断闭合于同一依赖闭包。`statuteText` 等 12 段引文逐字取自 `corpus/maritime_law.md`。

## 《海商法》第六章船舶租用合同：定期租船、光船租赁与法定停租

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipCharter`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipCharter`。

第六章四节共 37 条（一百二十七至一百六十三条）。本批落地 `MaritimeShipCharter.lean`（122 条定理），覆盖第一百二十七、一百二十八条与第一百三十八至一百六十三条，共 28 条；第一百二十九至一百三十七条的航次租船合同不重建——该节的实体规则是第一百二十九条第二款援引第四章，已分别落在 `MaritimeCargoCarriage` 与 `MaritimeCargoDocuments`。

### 一般规定：书面形式与「本章是补充性规则」

第一百二十七条第二款要求租船合同采书面形式，`all_three_kinds_need_writing` 证明三类租船合同一律适用、无例外；`oral_charter_fails_form` 表明口头订立不满足形式要件。

第一百二十八条是本章最重要的结构性条款：本章关于出租人与承租人权利义务的规定，「仅在租船合同没有约定或者没有不同约定时适用」。`chapterRuleEffective` 把它拆成两个自变量——法定结论与「另有不同约定」——并给出两向结论：`chapter_rules_are_default_only`（有不同约定时法定结论不适用）与 `default_rule_applies_without_agreement`（无不同约定时法定结论原样生效）。补充性不等于被架空，两者必须同时成立。

与之相对的是强制性：第六章唯一的无效条款是第一百二十九条第三款（航次租船违反第四十八条、第五十条的条款无效）。`chapter_six_has_one_void_clause` 与 `no_void_clause_in_time_or_bareboat` 把这条从条文枚举落实为命题，同时明确它只出现在航次租船节。**补充性与强制性不能混为一谈**：前者是「可以另约」，后者是「约了也无效」。

### 定期租船与光船租赁的八项结构差异

两节不是同一制度的两个版本，而是责任分配相反的两个体系。`time_versus_bareboat_differences` 一次证成八项差异，逐项都有条文依据：

| 项 | 定期租船 | 光船租赁 | 条文依据 |
|---|---|---|---|
| 配员 | 出租人配备船员 | 不配备船员 | 138 / 153 |
| 占有 | 条文只写「使用」 | 写明「占有、使用和营运」 | 138 / 153 |
| 保养维修 | 出租人采取合理措施恢复 | 承租人负责保养维修 | 142(1) / 156 |
| 保险 | 无条文 | 承租人按约定价值投保并付费 | — / 157 |
| 约定事项表 | 14 项，含船速、燃料消耗 | 16 项，含检验、维修、保险、解除条件 | 139 / 154 |
| 转租转让 | 转租只须及时通知 | 须出租人书面同意 | 146 / 159 |
| 设定抵押权 | 无限制 | 须承租人书面同意 | — / 160 |
| 欠租宽限 | 0 日 | 连续超过 7 日 | 149 / 161(1) |

约定事项表的差异由 `termListed` 与 `termCount` 机械核算：`time_charter_term_count` 为 14、`bareboat_term_count` 为 16；`speed_and_fuel_only_in_time` 与 `inspection_maintenance_insurance_termination_only_in_bareboat` 逐项给出归属。差异不是修辞：船速与燃料消耗入表，是因为承租人关心船舶性能而由出租人配员；船舶检验、维修、保险入表，是因为承租人自己维持船舶。

### 停租：法定的任意性规则，且只在定期租船存在

第一百四十二条第二款：船舶不符合约定的适航状态或者其他状态，不能正常营运**连续满二十四小时**的，对因此而损失的营运时间，承租人不付租金，但状态由承租人造成的除外。三个结论：

1. **门槛是二十四小时整**。`off_hire_needs_full_24_hours` 证明二十三小时不停租、二十四小时停租；`off_hire_hours_monotone` 给出对连续时长的单调性。
2. **不以出租人有过错为要件**（`off_hire_is_fault_independent`）。这与第一款「采取可能采取的合理措施」的尽力义务是两条独立的线：出租人已尽力而船舶仍不适航的，第一款不违反（`persisting_unfitness_is_not_maintenance_breach`），第二款的停租权照样成立。停租是无过错救济，不是违约救济。
3. **停租只免除「因此而损失的营运时间」的租金**，不是全额免租。`off_hire_deduction_conserves_total` 证明应付租金加免除额恰等于按总时长计算的租金；`off_hire_is_partial_not_full_waiver` 证明停租短于总时长时应付租金仍为正。

停租的规范属性要靠第一百二十八条与第一百六十二条两处拼接才说得清：

- 对定期租船，二十四小时规则**是法定的**（第一百四十二条直接适用），**但只是补充性的**（第一百二十八条允许不同约定）。`off_hire_is_a_default_rule` 同时证成两面：`offHireEffective true false = true`（无不同约定时法定成立）、`offHireEffective true true = false`（有不同约定时法定不适用）。所以正确的说法是「法定的任意性规则」，而不是在「法定」与「约定」之间二选一。
- 对光船租赁，第一百六十二条的准用清单是「第一百四十三条、第一百四十四条第一款、第一百五十一条和第一百五十二条」，**不含第一百四十二条**。`off_hire_rule_not_imported` 与 `off_hire_statutory_only_in_time_charter` 证明光船没有二十四小时法定停租。光船唯一的法定停租是第一百六十一条第二款：船舶灭失或者失踪的，租金自灭失或者得知其最后消息之日起停止支付，预付租金按比例退还（`bareboat_statutory_off_hire_only_on_loss`），其余停租靠约定。

准用清单的封闭性还有两处后果：第一百四十四条第二款（活动物、危险货物须事先征得出租人同意）不在准用之列（`dangerous_cargo_consent_not_imported`），第一百四十七条（所有权转让不影响合同）也不在准用之列（`ownership_transfer_rule_not_imported`）。`import_list_is_exactly_four` 给出准用项数恰为四项。

### 光船租赁与船舶担保物权的交叉

第一百五十八条第二款把扣押风险按致扣事由分配：`arrestLossBearer` 对所有权争议、出租人债务一律归出租人，对承租人占有使用营运的原因归承租人（`owner_bears_arrest_from_title_and_debt`、`charterer_bears_own_operation_arrest`）。这是「谁的原因谁承担」，与第一百五十八条第一款方向相反。

光船租赁本身不改变船舶优先权、留置权与抵押权的受偿位次：本章没有一条调整顺位的条款，且第一百五十三条以下移转的是占有与营运，不是所有权，故第二十五条「优先权不因船舶所有权转让而消灭」的例外也无从触发。`charterSecurityOrder` 直接复用 `MaritimeShipSecurity.securityPrecedes`，`bareboat_does_not_alter_security_order` 证明光租期间的受偿序与无光租时是同一个函数，`security_rank_independent_of_charter` 固定四类秩为 0/1/2/3，`lien_order_survives_bareboat` 给出扣押拍卖时的两支具体位次。

同时要把第一百五十条与第三十条切开：前者留置的是「船上属于承租人的货物和财产以及转租船舶的收入」，不是船舶本身。`hire_lien_covers_three_targets`、`hire_lien_excludes_third_party_cargo`、`hire_lien_is_not_ship_lien` 划定范围，`hire_lien_outside_security_ranking` 说明它不进入四类位次——两处「留置权」不是同一个制度。

### 欠租解除、最后航次与租购条款

第一百四十九条的定期欠租解除不设宽限期（`time_charter_termination_without_grace`），第一百六十一条第一款要求「连续超过七日」：`day_seven_insufficient` 证明第七日不成立、`day_eight_sufficient` 证明第八日成立。`same_default_different_grace` 把 0 与 7 并列，说明同样的欠租事实在两个体系下时间后果不同。

第一百五十二条的超期用船权须两项要件（合理计算的近似性、可能超过），`overrunHireRate` 取合同租金率与市场租金率之大者：`market_rate_dominates`（市场高则按市场）、`contract_rate_is_floor`（市场不高则仍按合同）、`overrun_rate_not_below_contract`（超期租金率不低于合同率）。

第一百六十三条的租购条款是「付清即移转」，与第八条的登记对抗不矛盾：`title_transfer_and_registration_are_distinct_relations` 把两者并置，前者解决内部归属，后者解决对外对抗，两个命题落在不同关系上，不构成冲突。

租期内的状态维持另有配合：第一百五十一条的还船状态以「自然磨损」为免责线（`natural_wear_excluded`、`excessive_wear_breaches`），修复与赔偿是选择关系（`redelivery_remedies_are_alternative`）；第一百四十八条的承租人份额以「扣除后的余额的百分之五十」表示，扣除的四项顺序不影响余额（`deduction_order_irrelevant`），`refund_and_used_are_complementary` 与 `off_hire_deduction_conserves_total` 一同把「按比例」写成可检验的守恒式。

### 发现的待补解释空白（均不作立法技术瑕疵）

1. **第一百四十条第二款的沉默后果**。承租人应在接到通知后四十八小时内将解除或继续租用的决定通知出租人，逾期不通知的后果条文未定。`decisionWindowRespected` 以「不迟于通知后第四十八小时」为口径（此处不用 `MaritimeCore.hoursElapsed`：该函数表达「已届满」且单调，与「是否在期间内」在届满日当日重合、其后分岔）。三种读法对「能否解除」「租金是否仍付」给相反答案（`silence_reading_gap`）。
2. **第一百四十二条第二款「其他状态」是否涵盖扣押**。定期节没有类似第一百五十八条的扣押分配条款，因出租人债务被扣押能否算「其他状态」进而停租，条文未明（`arrest_off_hire_readings_diverge`）。
3. **第一百五十二条市场租金率的确定时点**。还船日与航次结束日两个基准在「合同率不高于还船日市场率、还船日市场率低于航次结束日市场率」时给出不同结果（`market_rate_basis_diverges`）。
4. **第一百六十条违反所设抵押权的效力**。该条第二款只给赔偿责任，未定未经承租人书面同意的抵押权是无效还是有效而赔偿（`mortgage_without_consent_readings_diverge`）。
5. **光船租赁的登记**。本章逐条无「登记」字样（`chapter_six_mentions_registration` 四节全假），第一百二十七条只要求书面形式，第八条只把登记对抗系于所有权，故未登记的光船租赁对第三人的效力须由船舶登记规则填补，两读结论相反（`bareboat_registration_readings_diverge`、`no_chapter_six_basis_for_registration`）。
6. **第一百四十八条扣除超过救助款项时的负担**。扣除总额超过救助款项时余额为负，条文未定由谁负担；截断读法把份额记为零而超过部分无人负担（`excess_deduction_is_undetermined`）。

### 核心定理索引

| 专题节 | 定理 |
|---|---|
| 一般规定：书面形式与「本章是补充性规则」 | `all_three_kinds_need_writing`、`oral_charter_fails_form`、`chapter_rules_are_default_only`、`default_rule_applies_without_agreement`、`chapter_six_has_one_void_clause`、`no_void_clause_in_time_or_bareboat` |
| 定期租船与光船租赁的八项结构差异 | `time_versus_bareboat_differences`、`time_charter_term_count`、`bareboat_term_count`、`speed_and_fuel_only_in_time`、`inspection_maintenance_insurance_termination_only_in_bareboat` |
| 停租：法定的任意性规则，且只在定期租船存在 | `off_hire_needs_full_24_hours`、`off_hire_hours_monotone`、`off_hire_is_fault_independent`、`persisting_unfitness_is_not_maintenance_breach`、`off_hire_deduction_conserves_total`、`off_hire_is_partial_not_full_waiver`、`off_hire_is_a_default_rule`、`off_hire_rule_not_imported`、`off_hire_statutory_only_in_time_charter`、`bareboat_statutory_off_hire_only_on_loss`、`dangerous_cargo_consent_not_imported`、`ownership_transfer_rule_not_imported`、`import_list_is_exactly_four` |
| 光船租赁与船舶担保物权的交叉 | `owner_bears_arrest_from_title_and_debt`、`charterer_bears_own_operation_arrest`、`bareboat_does_not_alter_security_order`、`security_rank_independent_of_charter`、`lien_order_survives_bareboat`、`hire_lien_covers_three_targets`、`hire_lien_excludes_third_party_cargo`、`hire_lien_is_not_ship_lien`、`hire_lien_outside_security_ranking` |
| 欠租解除、最后航次与租购条款 | `time_charter_termination_without_grace`、`day_seven_insufficient`、`day_eight_sufficient`、`same_default_different_grace`、`market_rate_dominates`、`contract_rate_is_floor`、`overrun_rate_not_below_contract`、`title_transfer_and_registration_are_distinct_relations`、`natural_wear_excluded`、`excessive_wear_breaches`、`redelivery_remedies_are_alternative`、`deduction_order_irrelevant`、`refund_and_used_are_complementary` |
| 发现的待补解释空白（均不作立法技术瑕疵） | `silence_reading_gap`、`arrest_off_hire_readings_diverge`、`market_rate_basis_diverges`、`mortgage_without_consent_readings_diverge`、`chapter_six_mentions_registration`、`bareboat_registration_readings_diverge`、`no_chapter_six_basis_for_registration`、`excess_deduction_is_undetermined` |

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeShipCharter.lean` | `maritime_law` | 2025-10-28 | 第 8、30、127、128、138–152、153–163 条 | 122 |

主法源取第一百四十二条（停租），其余 29 条以 `supporting` 登记，`moduleJudgments` 登记 78 项实质判断，`statuteModel` 的模型值就是该元组，故法源与判断闭合于同一依赖闭包。

### 不建模的部分

第一百二十九至一百三十七条（航次租船）不重建，其当事人权利义务援引第四章、`MaritimeCargoCarriage` 已覆盖；「安全港口」「谨慎处理」「合理措施」「经合理计算」等行为标准与事实认定属外部事实；光船租赁登记的实体要件属船舶登记规则，本章无条文；海难救助款项的计算细节属第九章，本模块只取第一百四十八条的扣除与百分之五十。定期租船占有归属的学理争论不在文本射程内，本模块按条文写明的部分记录。

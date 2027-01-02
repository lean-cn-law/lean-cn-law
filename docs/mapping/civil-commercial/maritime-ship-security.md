## 《海商法》船舶物权的受偿顺序与共享内核

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore`、`CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipSecurity`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore`、`CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipSecurity`。

第十一章之外，海商法对同一船舶上竞合的担保物权给了三条各自独立的顺位规则：第十九条给抵押权内部的三段秩序，第二十三条给优先权内部的两层秩序，第三十条第三款只给一句相对位次。三条拼起来才是完整的受偿序。本批落地 `MaritimeCore.lean`（共享内核，30 条定理）与 `MaritimeShipSecurity.lean`（船舶物权，77 条定理）。

### 共有船舶设立抵押权的同意门槛（第 16 条）

共有人没有另行约定时，`mortgageConsentOk` 按共有形态选用门槛。按份共有看同意份额，共同共有看同意人数。同为三人中两人同意，若三人等份持有，按份共有达标，共同共有未达标（`by_shares_need_not_be_unanimous`）。

- 按份共有：`bySharesConsentOk` 要求 `0 < approvedDen` 且 `2 * approvedDen ≤ 3 * approvedNum`（`by_shares_consent_iff`）。同意份额为三分之一或二分之一均不通过，恰好三分之二通过。分母为零时，无论分子为何均返回 `false`（`by_shares_zero_denominator_fails`）。
- 共同共有：`jointConsentOk` 要求 `0 < total` 且 `approved = total`（`joint_consent_iff`）。全体同意才通过，少一人即不通过。总人数为零时无法确认全体同意，返回 `false`（`joint_no_owner_fails`）。

### 四类担保物权的受偿全序

`securityRank` 给四类各一个秩：优先权 0、留置权 1、已登记抵押权 2、未登记抵押权 3。前三级来自第三十条第三款「留置权先于船舶抵押权受偿，后于船舶优先权受偿」与第十九条第二项「已经登记的先于未登记的受偿」的直接拼接；第四级是第十九条第三项的比例受偿。

全序的三条性质逐条落实：`security_precedes_irrefl` 关掉自反，`security_precedes_asymm` 关掉反对称，`security_precedes_trans` 由秩上的 `Nat.lt_trans` 传递。`security_precedes_total` 给出三支穷尽——或者 a 先于 b，或者同类，或者 b 先于 a；`security_comparable` 把它收窄为「不同两类必有先后」，这就是「全序而非偏序」的正面表述：不存在既非先于、也非后于、也非同一顺位的一对。`security_strict_total` 再加强为「不同两类恰有一支成立」。

四类之间逐对成立的是 `four_kind_order`，另有三条单点结论：`maritime_lien_first`（优先权先于其余三类）、`ship_lien_between`（留置权后于优先权、先于两类抵押权）、`registered_before_unregistered_kind`。

### 第四类不是排序，是同顺位内的比例分配

未登记抵押权之间没有先后——第十九条第三项给的是「按照担保的债权比例受偿」，不是排序。`unregistered_no_priority` 证明两笔均未登记的抵押权互不先于，`unregistered_shares_ignore_time` 证明其分子只由债权额决定、与登记时间无关。故严格说来，四元结构是「三个受偿层 + 一个层内比例规则」：前三层排序，第四层与同顺位请求分摊。把第四层也说成排序，会把第十九条第三项读成第一项的变体。

### 层内还要再排序：秩 × 时间

第十九条第一项在「已登记抵押权」这一层内部还要按登记时间排，故完整的位次不是单参数的秩，而是「秩 × 该层内时间」的二元键：`payoutKey` 给出键，`keyPrecedes` 给字典序。由此得到两条互补结论：`key_class_dominates_time`（秩不同时登记时间不影响先后——优先权不因抵押权登记更早而退后）与 `key_same_class_uses_time`（同层时登记早者先受偿）。`key_precedes_total` 证明这个二元键上的字典序仍是全序。

### 费用先行是分配函数的减项

第二十四条把诉讼费用、保存拍卖变卖费用、为共同利益支付的其他费用列为从价款中先行拨付。`distributableProceeds` 把可分配价款定义为价款减费用，`fees_reduce_pool` 与 `fees_exhaust_pool` 给出两条边界。由于扣减发生在分层之前，费用不受任何顺位约束（`prior_total_maritime_lien` 说明第一层之前没有请求，其可分配额就是扣费后的价款本身）。

逐层受偿由 `kindTotal`（层内请求总额）、`priorTotal`（先于该层的请求总额）、`layerAvailable`（层内可分配余额）、`layerPaid`（层内实得，取层总额与余额的较小者）四个函数给出。核心反例命题是 `later_layers_zero_not_proportional`：第一层请求已用尽价款时，留置权与两类抵押权全部归零——后位请求权归零，而不是跨顺位按比例削减。比例只发生在同一顺位内部，由 `layer_takes_all_available_when_insufficient`（不足时该层恰用尽余额）与 `layer_full_when_sufficient`（足额时该层全额受偿）两条刻画。

### 优先权内部：基准序、但书与组内规则

第二十三条第一款给基准序（按第二十二条的项序，1 至 5），但书把第四项（海难救助）在后于第一项至第三项发生时提到最前；第二款给组内规则——第一、二、三、五项组内不分先后、不足按比例，第四项组内后发生先受偿。

`lienItemBaseRank` 与 `lienItemEffectiveRank` 分别给出基准序与含但书的有效序。`salvage_moves_to_front` 与 `salvage_stays_third` 是但书的两面，`tort_property_always_last` 固定第五项恒在最后，`other_items_keep_order` 与 `injury_before_dues` 证明但书只移动救助一项、不扰动第一至第三项的相对序。`lien_items_are_totally_ordered` 证明五项的有效秩两两不同（恰为 0 至 4 的一个排列），故优先权内部也是全序。

组内规则不同构是这条的要点：`two_group_regimes_differ` 把「按比例」与「逆时序」并列，`salvage_group_later_first` 给出逆时序的正面表述（先发生的请求反倒后受偿），`pro_rata_group_has_no_order` 说明同组按比例时谁都不先于谁。**组间规则与组内规则结构不同，不能统一实现**。

### 发现的解释空白

**已登记抵押权同一时间登记**（`same_registration_time_is_gap`）：第十九条第一项只说按登记时间先后，第三项的比例规则只给未登记的。登记时间相同时两条都不适用，第一项给不出唯一顺位。这是规则未覆盖而非条文自相矛盾，登记为待补解释空白，不当作立法技术瑕疵。

**第二十三条但书的量词读法**（`hook_quantifier_readings_diverge`）：但书写「后于第一项至第三项发生」。全称读法（晚于全部三项）使顺位唯一；存在量词读法（晚于其中任一项）会出现「救助先于港口费、港口费先于工资、工资先于救助」的循环。本模块按全称读法建模，并把两读的分歧证成可比较的命题。取时点（工资 1、人身伤亡 3、港口规费 5、救助 4），全称读法不触发、存在读法触发，两读对「救助是否提到最前」给相反答案。

### 共享内核：哪些是实质判断，哪些只是工具

`MaritimeCore.lean` 分四块：计算单位与换算、期间代数、比例分配、顺位抽象。标注按「改了这个定义法条结论会不会变」来分。

标 `legal_model` 的四个函数是实质的：`sdrToRmbFen` 直接编码第三百零六条第二句的换算（人民币数额 = 每单位 SDR 的人民币分 × SDR 数）；`periodElapsed` 编码「满一年」「满六十日」的判据（起算日加期间不迟于该日）；`proRataNumerator` 编码第十九条第三项、第二十三条第二款等处的按比例受偿（分子 = 池 × 权重）；`outranks` 编码「先于受偿」。另有五项同属实质：`calcUnitIsSdr`（第一款计算单位即特别提款权）、`convertAt`（按指定基准日换算）、`hoursElapsed`（以小时计的届满）、`suspendedExpiry`（中止后届满日）、`totalWeight`（比例分母）。

标 `legal_auxiliary` 的是承载外部事实或编号的结构：`SdrRate`（汇率水平由国际货币基金组织发布，条文明文不规定其数值）、`ConversionDate`（三个基准日的枚举）、`Weighted`（权项编号与权重）、`Rank`（秩的载体）、`PeriodUnit`（日与小时的枚举），以及分配守恒的算术引理。判断依据是：这些结构换成别的表示，法条结论不变；反之 `sdrToRmbFen` 若改成除法或换成别的汇率基准，第三百零六条的结论立刻变。

期间部分最实质的一条是 `bar_on_suspension_is_effective`：第二十八条第二款「一年期限不得中止或者中断」若允许中止，届满日必然后移，故「允许中止并以中止后日期为届满日」与该款不能同时成立。这把一句禁止性规定从注释变成了可检验的不相容。

### 核心定理索引

| 专题节 | 定理 |
|---|---|
| 共有船舶设立抵押权的同意门槛（第 16 条） | `by_shares_consent_iff`、`by_shares_zero_denominator_fails`、`one_third_approval_fails`、`exactly_two_thirds_passes`、`half_fails`、`joint_consent_iff`、`joint_no_owner_fails`、`joint_requires_all`、`joint_missing_one_fails`、`by_shares_need_not_be_unanimous` |
| 四类担保物权的受偿全序 | `security_precedes_irrefl`、`security_precedes_asymm`、`security_precedes_trans`、`security_precedes_total`、`security_comparable`、`security_strict_total`、`four_kind_order`、`maritime_lien_first`、`ship_lien_between`、`registered_before_unregistered_kind` |
| 第四类不是排序，是同顺位内的比例分配 | `unregistered_no_priority`、`unregistered_shares_ignore_time` |
| 层内还要再排序：秩 × 时间 | `key_class_dominates_time`、`key_same_class_uses_time`、`key_precedes_total` |
| 费用先行是分配函数的减项 | `fees_reduce_pool`、`fees_exhaust_pool`、`prior_total_maritime_lien`、`later_layers_zero_not_proportional`、`layer_takes_all_available_when_insufficient`、`layer_full_when_sufficient` |
| 优先权内部：基准序、但书与组内规则 | `salvage_moves_to_front`、`salvage_stays_third`、`tort_property_always_last`、`other_items_keep_order`、`injury_before_dues`、`lien_items_are_totally_ordered`、`two_group_regimes_differ`、`salvage_group_later_first`、`pro_rata_group_has_no_order` |
| 发现的解释空白 | `same_registration_time_is_gap`、`hook_quantifier_readings_diverge` |
| 共享内核：哪些是实质判断，哪些只是工具 | `bar_on_suspension_is_effective` |
| 共享内核定理（计算单位、期间代数与比例守恒） | `calc_unit_is_sdr`、`conversion_depends_on_base_day`、`empty_list_no_numerator`、`empty_pool_no_allocation`、`hours_boundary`、`hours_not_elapsed_before`、`mul_sum_weight`、`not_outranks_iff`、`numerator_conserve`、`numerator_double`、`outranks_asymm`、`outranks_irrefl`、`outranks_strict_total`、`outranks_total`、`outranks_trans`、`period_boundary`、`period_elapsed_iff`、`period_monotone_day`、`period_monotone_duration`、`period_not_elapsed_before`、`sdr_add`、`sdr_monotone`、`sdr_mul_comm`、`sdr_strict_monotone`、`sdr_zero`、`single_item_numerator`、`suspended_expiry_not_before`、`suspension_moves_expiry`、`totalWeight_cons` |

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeCore.lean` | `maritime_law` | 2025-10-28 | 第 19、23、28、30、306 条 | 30 |
| `MaritimeShipSecurity.lean` | `maritime_law` | 2025-10-28 | 第 12、16、17、18、19、20、22、23、24、25、27、28、30、31、32 条 | 77 |

`MaritimeCore` 以第三百零六条为主法源，第 19、23、28、30 条以 `supporting` 登记；`MaritimeShipSecurity` 以第十九条为主法源，其余十四条以 `supporting` 登记。两个模块的 `moduleJudgments` 分别登记 9 项与 34 项实质判断，`statuteModel` 的模型值就是该元组，故法源与判断闭合于同一依赖闭包。

### 不建模的部分

第十一条（抵押权定义）作为类型接口由第十二条的设立要件承接；第十三条的登记项目、第十四条的建造中船舶抵押登记文件、第十五条的强制投保义务、第二十一条的优先权定义、第二十六条的随请求转移、第二十九条的责任限制章边界留待本批其余模块或下一批。登记机关的审查标准、扣船与拍卖的程序要件（第二十七条已作为布尔要件登记，具体程序属《海事诉讼特别程序法》）、海事赔偿责任限制（第二十九条明文把本章排除在第十一章影响之外）均属外部事实或他法，本模块不代建。

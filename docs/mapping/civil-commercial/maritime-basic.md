## 《海商法》总则、涉外关系的法律适用与附则：船舶定义、国籍挂旗与冲突规范

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeBasic`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeBasic`。

第一章「总则」（第一至六条，6 条）、第十五章「涉外关系的法律适用」（第二百九十五至三百零五条，11 条）与第十六章「附则」（第三百零六至三百一十条，5 条）落地 `MaritimeBasic.lean`（34 条定理），覆盖 22 条。语料的实际分章口径是：第十五章 295 至 305、第十六章 306 至 310；第三百零六条的计算单位换算已由 `MaritimeCore.lean` 建模，本模块 `import` 复用。

### 总则：海上运输与船舶（第二、三条）

**海上运输（第 2 条）**：`SeaCarriage` 承载运输对象（`CarriageKind`：货物、旅客）与运输区段（`CarriageRoute`：全程海上、海江之间直达、江海之间直达、纯内河）。`isSeaCarriage` 恰在非纯内河的三个区段为真，`is_sea_carriage_iff` 证明判据等价于「区段不是纯内河」；`goods_and_passenger_both_sea_carriage` 与 `direct_and_inland_routes` 证明两类运输对象与两种直达方向都算海上运输、纯内河运输不算。

**船舶（第 3 条）**：`Ship` 承载五项事实——是否海船、是否为其他海上移动式装置、是否用于军事、是否政府公务、总吨位；另有属具标识。`isShip` 的判据是：

```
isShip s = (s.isSeaGoing || s.isOtherMobileMarineUnit) && !s.military && !s.governmentService && 20 < s.grossTonnage
```

- **排除**：用于军事的船舶、政府公务的船舶（`military_government_and_inland_excluded`）；20 总吨以下的小型船艇（`tonnage_threshold` 证明 19、20 总吨均排除，21 总吨起才属船舶，按「以下包含本数」的通例，20 总吨本身计入「以下」而属小型船艇）。小型船艇按总吨位口径给定，不另设独立事实参数。纯内河船舶（既非海船也非海上移动式装置）也不属本条船舶。
- **其他海上移动式装置**：如海上钻井平台，同样构成船舶（`sea_going_and_mobile_units_are_ships`）。
- **属具**：有无属具不改变 `isShip` 的结论（`tackle_does_not_change_status`），即属具随船而不单独成为判据。
- `is_ship_iff` 给出判据的完整展开。`Ship` 与 `isShip` 是本模块给出的权威定义；其余海商法业务模块以各自的 Bool 事实承载船舶要件，本批次未改动它们。

### 国籍、挂旗与国内港口间经营（第四、五条）

- **登记与国旗（第 4 条）**：`FlagFacts` 承载是否经依法登记取得中国国籍、是否依法悬挂中国国旗、是否违法悬挂其他国家、地区或者组织的旗帜。`mayFlyChineseFlag` 以登记为唯一判据（「有权」，不是「应当」）；`flagBreach` 为「中国籍且未依法悬挂中国国旗」或「违法悬挂他国旗帜」的析取。`registered_ship_has_flag_right` 与 `flag_breach_rule` 分别证明登记即有权挂旗、依法悬挂不构成违反、中国籍未依法悬挂与违法挂他旗构成违反、外国籍船舶合法悬挂外国旗不落入该款。
- **国内港口间的运输和拖航（第 5 条）**：`CoastalTradeFacts` 以 `ShipNationality`（chinese/foreign）、法律行政法规另有规定的除外（`statuteException`）与国务院交通运输主管部门批准（`transportMinistryApproval`）承载。`mayOperateDomesticPortTrade`：中国籍船舶可以经营；外国籍船舶须有批准或者法律、行政法规的例外。`coastal_trade_rule` 证明中国籍可经营、外国籍未经批准且无例外不得经营；`foreign_ship_permitted_by_approval_or_exception` 证明批准与例外两种情形均可经营。

### 立法目的与主管机关（第一、六条）

- 第 1 条的五项立法目的以 `LegislativeAim` 枚举（海上运输关系、船舶关系、当事人各方合法权益、海洋生态环境保护、海上运输和经济贸易高质量发展），`legislative_aims_recorded` 证明清单五项俱全。
- 第 6 条的三类监督管理主体以 `SupervisoryAuthority` 枚举（国务院交通运输主管部门、有关地方人民政府、地方人民政府交通运输主管部门），`supervisory_authorities_recorded` 证明三类主体在册。

### 涉外关系的法律适用（第二百九十五至三百零五条）

冲突规范以 `LegalSystem` 枚举承载连结点（船旗国、法院地、侵权行为地、理算地、航程终止地、损害结果发生地、登记国、建造地、被留置地、最密切联系地、新船旗国、原船舶登记国），并建成一组选择函数。给定争议类型与相关事实，选择函数直接返回适用法域：

| 条文 | 争议 | 连结点 / 规则 | 选择函数 | 定理 |
|---|---|---|---|---|
| 295 | 合同 | 当事人可选择（法律另有规定除外）；未选择适用最密切联系地；装货港或者卸货港在境内的国际海上货物运输合同适用第四章 | `partyChoiceRespected`、`contractDefaultLaw`、`chapterFourApplies` | `party_choice_and_closest_connection`、`domestic_port_international_carriage_applies_chapter_four` |
| 296 | 船舶所有权 | 船旗国法；船旗变更后适用新船旗国法（光船租赁引起的除外）；建造中已登记适用登记国法、未登记适用建造地法 | `ownershipAfterFlagChange`、`constructionVesselLaw` | `ownership_flag_change_rule`、`construction_vessel_law_rule` |
| 297 | 船舶抵押权 | 船旗国法；光船租赁以前或者期间设立的适用原船舶登记国法；建造中同上 | `shipMortgageLaw`、`constructionVesselLaw` | `ship_mortgage_rule`、`under_construction_mortgage_uses_same_rule` |
| 298 | 船舶优先权 | 法院地法 | `maritimeLienLaw` | `security_interest_conflict_rules` |
| 299 | 船舶留置权 | 被留置地法 | `possessoryLienLaw` | `security_interest_conflict_rules` |
| 300 | 优先权、留置权、抵押权相互受偿顺序 | 法院地法 | `lienPriorityLaw` | `security_interest_conflict_rules` |
| 301 | 船舶碰撞责任 | 当事人协议优先；无协议时同一国籍船舶之间适用船旗国法；公海碰撞适用法院地法；其他适用侵权行为地法 | `collisionLaw` | `collision_law_rule`、`collision_agreement_always_wins` |
| 302 | 共同海损 | 理算适用理算地法；分摊请求有协议按协议，无协议适用航程终止地法 | `generalAverageAdjustmentLaw`、`generalAverageContributionLaw` | `general_average_conflict_rules` |
| 303 | 海事赔偿责任限制 | 法院地法 | `liabilityLimitationLaw` | `limitation_and_oil_pollution_conflict_rules` |
| 304 | 船舶油污损害责任 | 油污损害结果发生地法 | `oilPollutionLaw` | `limitation_and_oil_pollution_conflict_rules` |
| 305 | 适用外国法律 | 不得损害中华人民共和国的公共利益（公共秩序保留） | `foreignLawMayApply` | `foreign_law_public_interest_bar` |

`collision_agreement_always_wins` 证明当事人协议在任何情形下优先（不受同一国籍、公海或者侵权行为地规则影响）。第 301 条同一国籍与公海两个连结点重叠时按特别规则优先：同一国籍船舶即使在公海碰撞也适用船旗国法（`collision_law_rule` 含该算例）。

### 附则（第三百零六至三百一十条）

- **第 306 条（计算单位）**：`sdrBaseDays` 登记三个换算基准日（法院判决之日、仲裁机构裁决之日、当事人协议之日），复用 `MaritimeCore.ConversionDate`。`sdr_definition_reuses_core` 复用 `MaritimeCore.calc_unit_is_sdr` 与 `MaritimeCore.sdr_add`（换算对计算单位数可加）。换算函数 `sdrToRmbFen`、汇率结构 `SdrRate`、基准日枚举 `ConversionDate` 均在 `MaritimeCore`，本模块不重复定义。
- **第 307 条（条约优先与国际惯例）**：`treatyPrecedence` 当且仅当我国是条约当事方、条约与本法有不同规定且该条款未被声明保留时为真；`treaty_precedence_rule` 证明三种不适用情形。`customMayApply` 要求法律和条约均无规定且不损害公共利益；`custom_law_rule` 证明三组算例。
- **第 308 条（国际合作与对等反制）**：`stateSupportsInternationalMaritimeCooperation` 记录国家支持国际海运合作；`reciprocalMeasuresPermitted` 以存在歧视性措施为条件；`international_cooperation_and_reciprocity` 证明两种情形。
- **第 309 条（互保组织）**：`MutualMember` 枚举船舶所有人、船舶经营人、船舶管理人、船舶承租人四类会员；`MutualCoverKind` 枚举损失、责任、费用三类承保对象；`mutual_protection_organization_rule` 证明四类会员与三类承保对象均在列。
- **第 310 条（施行日期）**：`maritimeLawCommencement` 为 2026 年 5 月 1 日，`maritime_law_commencement` 证明。

### 建模边界与解释空白

- 「海上移动式装置」「用于军事的、政府公务的」「歧视性的」「实际情况」等属事实认定或由其他规范界定，以 Bool 参数承载，不展开认定程序。
- **解释口径**：第 295 条「法律另有规定的除外」以 `statuteSpecialRule` 表示，除外后适用何种法律由该特别规定决定，本模块不预设；第 296 条光船租赁引起的船旗变更「除外」按仍适用原船旗国法处理；第 301 条同一国籍与公海竞合按特别规则优先。
- **解释空白**：第十五章未规定外国法查明不能时的处理（是否替代适用法院地法）、未规定反致与转致，也未规定公共秩序保留之外的强制性规范；本模块不创设这些规则。
- 第 306 条的 SDR 换算与期间代数复用 `MaritimeCore`，本模块不重复建。

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeBasic.lean` | `maritime_law` | 2025-10-28 | 第 1 至 6、295 至 310 条 | 34 |

法源登记：本模块逐条登记 `statuteText`（第 1 条，主法源）及 `statuteText2` 至 `statuteText6`、`statuteText295` 至 `statuteText310`，共 22 个 `@[legal_source]`，引文逐字取自 `corpus/maritime_law.md`。

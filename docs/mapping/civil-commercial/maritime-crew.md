## 《海商法》第三章船员：船长的职权、离船次序与代理规则

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCrew`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCrew`。

第三章「船员」（第三十三至四十二条，10 条）落地 `MaritimeCrew.lean`（25 条定理），覆盖第三十三条至第四十二条全部条文；第一节一般规定（33 至 36）与第二节船长（37 至 42）。

### 船员的范围（第三十三条）

第三十三条「船员，是指包括船长在内的船上一切任职人员」以 `Crew` 结构承载在船、在船任职、船长职务标识三项事实。`isCrew` 的判据是「在船且在船任职」（`is_crew_iff`）；`crew_includes_master_and_excludes_non_serving` 同时证明船长计入船员、在船但非任职人员（如旅客）不计入船员。是否属于「任职人员」属外部事实。

### 证书要求与 delegation（第三十四、三十五条）

| 条文 | 主体与条件 | 要求 |
|---|---|---|
| 34 第一款 | 中国籍船员 | 依照有关船员管理的法律、行政法规取得船员适任证书和健康证明 |
| 34 第二款 | 外国籍船员在中国籍船舶工作 | 按照有关船员管理的法律、行政法规的规定执行 |
| 35 | 从事国际航行船舶的中国籍船员 | 依法持有海事管理机构颁发的海员证和有关证书 |

`certificateRequired` 对中国籍船员的适任证书、健康证明两类均要求（`chinese_crew_certificate_requirement`）；该款不直接覆盖外国籍船员（`foreign_crew_certificate_outside_paragraph_one`，不等于外国籍船员没有证书要求，第二款另行转致）。`foreignCrewOnChineseShip` 识别「外国籍 × 中国籍船舶」（`foreign_crew_on_chinese_ship_covered`）；`seafarerBookRequired` 要求「中国籍 × 国际航行」两项（`chinese_international_voyage_seafarer_book`）。

**delegation 占位**：具体证书种类、取得条件、签发与查验规则由「有关船员管理的法律、行政法规」规定；`certificateStandardsDelegated` 只登记这一授权接口（`certificate_standards_delegated`），未在下位法层面展开。

### 劳动合同与转致（第三十六条）

`crewEmploymentContractRequired` 记录船员用人单位应当依照有关法律、行政法规和我国缔结或者参加的有关船员劳动与社会保障国际条约的规定与船员订立劳动合同；`crewGapDelegated` 记录船员任用与劳动社会保障权利义务本法没有规定的适用有关法律、行政法规。两者以 `labor_contract_and_delegation` 证成。

### 船长职权（第三十七至三十九条）

- **管理与指挥、命令与保护（第 37 条）**：`orderBinds` 以「在职权范围内」为必要前提，对船员、旅客和其他在船人员产生执行义务（`order_within_scope_binds_onboard`）；职权范围外不在本款「应当执行」的射程内（`order_outside_scope_not_binding`）。`ProtectedObject` 枚举船舶、在船人员、文件、邮件、货物、其他财产、生态环境七类受保护对象，`masterProtectionDuty` 对七类均为真（`master_protects_all_objects`）。
- **禁闭与案情报告书（第 38 条）**：`masterMayConfine` 以「涉嫌在船上进行违法犯罪活动」为条件（`master_confine_power`）；采取后应当制作案情报告书，由船长和两名以上在船人员签字，`twoSignersSufficient` 以 `n ≥ 2` 给出人数门槛（`two_signers_sufficient`，与第 39 条两名证人共用）。
- **出生、死亡与遗嘱（第 39 条）**：`vitalEventLoggingRequired` 覆盖出生、死亡两类事件；`deathCertificateInventoryRequired` 只对死亡证明书要求遗物清单（`vital_records_and_inventory`）；`willAttestationRequired` 记录遗嘱证明义务（`will_attested`）。条文另要求两名证人参加制作证明书，与第 38 条共用人数门槛。

### 施救与弃船次序（第四十条）

第四十条第一款的施救义务与弃船权限分别以外部事实为条件：`masterOrganizesRescue` 对应「危及在船人员和财产安全」（`rescue_duty_when_endangered`）；`masterMayAbandon` 对应「沉没、毁灭不可避免」（`abandon_only_when_inevitable`）。

弃船离船次序（第 40 条第二款）用 `EvacueeClass`（旅客、船员、船长）与 `abandonRank`（0、1、2）建模，`leavesBefore` 以秩小者先离船：

- **类别层面是全序**：`evacuation_strict_stages` 证明旅客先于船员、船员先于船长、旅客先于船长；`evacuation_order_total` 证明任意两类或者同类、或者一方先于另一方。
- **个体层面是偏序（同类并列）**：`master_last_and_same_class_tie` 证明船长不先于任何类别（船长最后离船），且同一类别内不产生「先于」关系（旅客之间、船员之间无先后，可并列离船）。

因此不是给每个人排定的全序，而是「三类顺位严格全序 × 类内无次序」的分层结构。船长最后离船是绝对规则，不因职务代理或者引航员在船而改变。离船前的抢救与防污措施以 `PreDepartureItem` 枚举八类明文对象（航海日志、轮机日志、油类记录簿、无线电记录簿、本航次使用过的海图和文件、贵重物品、邮件和现金、关闭油舱阀门等设备），`preDepartureMeasureDue` 对八类均为真（`pre_departure_measures_due`）；条文「等设备」属例示，枚举外对象不作判断。

### 引航员与船长责任（第四十一条）

`masterCommandResponsibilityDischargedByPilot` 对引航员在船与否一律为假：引航员引领船舶不解除船长管理、指挥船舶的责任（`pilot_does_not_discharge_command`）。该条只规定责任不解除，不推导引航员本身责任的有无。

### 代理规则的边界与解释空白（第四十二条）

第四十二条只规定船长在航行中死亡或者因故不能执行职务时，由**驾驶员中职务最高的人代理船长职务**（法定职务代理）；`mayActAsMaster` 要求船长缺位、驾驶员身份、职务最高三项同时成立（`highest_deck_officer_may_act`），并在下一个港口开航前由船舶所有人、船舶经营人或者船舶管理人指派新船长接任（`newMasterRequiredBeforeNextDeparture`、`new_master_before_next_departure`）。

**边界**：第三章**未**规定船长对外代表船东订立商业合同的一般权限、委托代理、表见代理或者越权代理的效力。船长代表船东订立救助合同的特别权限见第一百八十四条，属 `MaritimeSalvage.lean`，不在本模块法源登记之内；本章不创设一般商业代理权，也未规定越权代理的效力，本模块将这两项登记为解释空白，不把第四十二条的职务代理解释为对外代理权的一般规定。

### 建模边界

「涉嫌进行违法犯罪活动」「必要措施」「职权范围」「有关方面」「家属」「沉没、毁灭不可避免」「危及在船人员和财产安全」等属事实认定或须由其他规范界定，以 Bool 参数或枚举承载，不展开认定程序。「其他在船人员」在第三十七条第二款、第四十条第一款与船员、旅客并列，以 `OnboardRole.otherOnboard` 承载，不判断其是否属于第三十三条的「任职人员」。船长职权中涉及货物运输、海难救助、碰撞、共同海损等章的特别规则不在本模块重复。证书标准、船员劳动与社会保障等授权下位法事项仅设接口。

### 核心定理索引

| 专题节 | 定理 |
|---|---|
| 船员的范围（第三十三条） | `is_crew_iff`、`crew_includes_master_and_excludes_non_serving` |
| 证书要求与 delegation（第三十四、三十五条） | `chinese_crew_certificate_requirement`、`foreign_crew_certificate_outside_paragraph_one`、`foreign_crew_on_chinese_ship_covered`、`chinese_international_voyage_seafarer_book`、`certificate_standards_delegated` |
| 劳动合同与转致（第三十六条） | `labor_contract_and_delegation` |
| 船长职权（第三十七至三十九条） | `order_within_scope_binds_onboard`、`order_outside_scope_not_binding`、`master_protects_all_objects`、`master_confine_power`、`two_signers_sufficient`、`vital_records_and_inventory`、`will_attested` |
| 施救与弃船次序（第四十条） | `rescue_duty_when_endangered`、`abandon_only_when_inevitable`、`evacuation_strict_stages`、`evacuation_order_total`、`master_last_and_same_class_tie`、`pre_departure_measures_due` |
| 引航员与船长责任（第四十一条） | `pilot_does_not_discharge_command` |
| 代理规则的边界与解释空白（第四十二条） | `highest_deck_officer_may_act`、`new_master_before_next_departure` |

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeCrew.lean` | `maritime_law` | 2025-10-28 | 第 33 至 42 条 | 25 |

主法源取第三十三条（船员定义）；其余九条以 `relatedProvision` 登记于 `statuteModel.supporting`；`moduleJudgments` 登记 24 项实质判断（全部 24 个实质 `@[legal_model]` 定义均在元组中），模型值即该元组，故法源与判断闭合于同一依赖闭包。`statuteText` 及 `statuteText34` 至 `statuteText42` 共 10 段引文逐字取自 `corpus/maritime_law.md`。`Crew`、`CrewNationality`、`CertificateKind`、`OnboardRole`、`ProtectedObject`、`EvacueeClass`、`PreDepartureItem` 等类型以 `legal_auxiliary` 标注。

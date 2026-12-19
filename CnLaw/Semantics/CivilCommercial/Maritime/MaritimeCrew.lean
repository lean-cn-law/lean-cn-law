import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCrew — 海商法船员

来源：`corpus/maritime_law.md`（2025-10-28 修订本，2026-05-01 施行）第三章「船员」，
第三十三条至第四十二条，共 10 条（第一节一般规定 33 至 36，第二节船长 37 至 42）。
本模块覆盖第三章全部 10 条。

## 一、船员的定义（第三十三条）

第三十三条规定「船员，是指包括船长在内的船上一切任职人员」。本模块以 `Crew` 结构
承载「在船」「任职」「船长职务标识」三项事实，`isCrew` 的判据是在船且在船任职；
船长标识不排除其船员身份，故 `crew_includes_master_and_excludes_non_serving` 同时
证明船长计入船员、在船但非任职人员（如旅客）不计入船员。是否属于「任职人员」是
事实认定，本模块不展开用工关系判断。

## 二、证书要求与授权接口（第三十四、三十五条）

1. **中国籍船员（第 34 条第一款）**：应当依照有关船员管理的法律、行政法规取得船员
   适任证书和健康证明。`certificateRequired` 把中国籍船员对两类证书的要求一并标为
   真；外国籍船员不在该款直接要求之内（`foreign_crew_certificate_outside_paragraph_one`
   只说明本款不直接覆盖，不表示外国籍船员无证书要求）。
2. **外国籍船员在中国籍船舶工作（第 34 条第二款）**：按照有关船员管理的法律、行政
   法规执行。`foreignCrewOnChineseShip` 识别国籍与船旗两项条件。
3. **国际航行船舶的中国籍船员（第 35 条）**：应当依法持有中华人民共和国海事管理
   机构颁发的海员证和有关证书。`seafarerBookRequired` 要求中国籍且国际航行两项。
4. ** delegation 占位 **：具体证书种类、取得条件、签发与查验规则由「有关船员管理的
   法律、行政法规」规定，本章只设接口；`certificateStandardsDelegated` 记录证书标准
   的规范来源属于下位法，未在下位法层面展开。

## 三、劳动合同（第三十六条）

船员用人单位应当依照有关法律、行政法规和我国缔结或者参加的有关船员劳动与社会保障
国际条约的规定，与船员订立劳动合同（`crewEmploymentContractRequired`）。船员任用与
劳动社会保障权利义务本法没有规定的，适用有关法律、行政法规（`crewGapDelegated`）。
本条后半句为转致条款，本模块只登记此项授权接口，不替代劳动法规定的具体判断。

## 四、船长职权（第三十七至三十九条）

1. **管理与指挥（第 37 条第一款）**：船长负责管理和指挥船舶。
2. **命令的执行范围（第 37 条第二款）**：船长在其**职权范围内**发布的命令，船员、
   旅客和其他在船人员应当执行。`orderBinds` 以「在职权范围内」为必要前提，船长发令
   一方不在受命人员之列；超出职权范围的命令不在本款强制执行的射程内（边界只以 Bool
   参数表达，职权范围的具体界定属解释问题，见下）。
3. **保护义务（第 37 条第三款）**：船长应当采取必要措施保护船舶和在船人员、文件、
   邮件、货物以及其他财产，防治船舶污染生态环境。`ProtectedObject` 枚举七类受保护
   对象，`masterProtectionDuty` 对七类均为真。
4. **禁闭与报告（第 38 条）**：为保障在船人员和船舶的安全，船长对在船上涉嫌进行
   违法犯罪活动的人员有权采取禁闭或者其他必要措施，并防止隐匿、毁灭、伪造证据；
   采取后应当制作案情报告书，由船长和两名以上在船人员签字，连同被采取措施人员送交
   有关机关。`masterMayConfine` 以「涉嫌违法犯罪」为条件，`twoSignersSufficient`
   给出「两名以上」的签字人数门槛（与第 39 条两名证人共用同一人数门槛）。
5. **出生、死亡与遗嘱（第 39 条）**：船长应当将船上发生的出生或者死亡事件记入
   航海日志，并在两名证人的参加下制作证明书；死亡证明书应当附有死者遗物清单；
   死者有遗嘱的，船长应当予以证明；证明书和遗嘱由船长保管并送交家属或者有关方面。
   `vitalEventLoggingRequired` 覆盖出生、死亡两类事件，`deathCertificateInventoryRequired`
   只对死亡证明书要求遗物清单，`willAttestationRequired` 记录遗嘱证明义务。

## 五、海上事故与弃船次序（第四十条）

1. **施救义务**：船舶发生海上事故，危及在船人员和财产安全时，船长应当组织船员和
   其他在船人员尽力施救。`masterOrganizesRescue` 以「危及在船人员和财产安全」为条件。
2. **弃船决定权**：在船舶沉没、毁灭不可避免的情况下，船长有权作出弃船决定。
   `masterMayAbandon` 以「沉没、毁灭不可避免」为条件；不满足该条件时本款不授权弃船。
3. **离船次序**：弃船时，船长应当采取一切措施，**首先组织旅客安全离船，然后安排
   船员离船，船长应当最后离船**。`EvacueeClass` 只区分旅客、船员（除船长）、船长
   三类；`abandonRank` 分别为 0、1、2，`leavesBefore` 以秩小者先离船。
   - **类别层面是全序**：`evacuation_strict_stages` 证明旅客先于船员、船员先于船长、
     旅客先于船长；`evacuation_order_total` 证明任意两类或者同类、或者一方先于另一方。
   - **个体层面是偏序（同类并列）**：`master_last_and_same_class_tie` 证明船长不先于
     任何类别，且船员之间不存在先后（`leavesBefore .crewMember .crewMember = false`）。
     法条没有规定旅客之间、船员之间的先后，同一类别可并列离船。故整体是「三类顺位
     的严格全序 × 类内无次序」的分层结构，而非在每个人之间排定的全序。
   - **船长最后离船是绝对规则**：不因船长职务代理、引航员在船等情形改变。
4. **离船前的抢救与防污措施**：船长应当指挥船员尽力抢救航海日志、轮机日志、油类
   记录簿、无线电记录簿、本航次使用过的海图和文件、贵重物品、邮件和现金，并指挥
   船员关闭油舱阀门等设备。`PreDepartureItem` 枚举上述八类对象，`preDepartureMeasureDue`
   对八类均为真。法条用「等设备」，属例示而非封闭清单，本模块对枚举外的对象不作出
   判断。

## 六、引航员与船长责任（第四十一条）

第四十一条规定船长管理船舶和指挥船舶的责任，不因引航员引领船舶而解除。
`masterCommandResponsibilityDischargedByPilot` 对引航员在船与否一律为假：引航员
引领不免除船长的法定管理、指挥责任。该条只规定责任不解除，未规定引航员本身的
责任分配，故不推导引航员责任的有无。

## 七、船长职务的代理与继任（第四十二条）——代理规则的边界

1. **职务代理**：船长在航行中死亡或者因故不能执行职务时，应当由驾驶员中职务最高
   的人代理船长职务。`mayActAsMaster` 要求「船长缺位」「驾驶员」「职务最高」三项
   同时成立；`highest_deck_officer_may_act` 证明三项具备时可代理、缺位不成立或
   并非职务最高者时不在本句授权之内。
2. **新任船长的指派期限**：在下一个港口开航前，船舶所有人、船舶经营人或者船舶
   管理人应当指派新船长接任（`newMasterRequiredBeforeNextDeparture`）。
3. **代理规则边界与解释空白**：第三章**只**规定船长缺位时由驾驶员中职务最高者代理
   职务（法定职务代理），**未**规定船长对外代表船东订立商业合同的一般权限、委托
   代理、表见代理或者越权代理的效力。船长代表船东订立救助合同的特别权限见第一百
   八十四条（本模块外的 MaritimeSalvage）；本章不创设一般商业代理权。故本模块不建模
   「越权代理的效力」，将其登记为解释空白，避免把第四十二条的职务代理解释为对外
   代理权的一般规定。

## 八、建模边界

- 条文中的「涉嫌进行违法犯罪活动」「必要措施」「职权范围」「有关方面」「家属」
  「沉没、毁灭不可避免」「危及在船人员和财产安全」等属事实认定或须由其他规范界定，
  以 Bool 参数或枚举承载，不展开认定程序。
- 「其他在船人员」在第三十七条第二款、第四十条第一款与船员、旅客并列，本模块以
  `OnboardRole.otherOnboard` 承载，不判断其是否属于第三十三条的「任职人员」。
- 船长职权中的管理、指挥内容不只第三十七至三十九条有规定，本章与货物运输、海难
  救助、碰撞、共同海损等章的特别规则并存；本模块只覆盖第三章人事性职权，不重复
  其他章的业务权限。
- 证书标准、船员劳动与社会保障等授权下位法事项仅设接口，不编造下位法内容。
- 弃船次序只在「旅客—船员—船长」三类之间排序，类内先后未作规定，已显式证成。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCrew

/-! ## 一、条文覆盖与章数核算 -/

/-- 本模块覆盖的条文数：海商法第三章共十条（第三十三至四十二条）。 -/
@[legal_model]
def chapterArticleCount : Nat := 10

/-- 条号是否落在本模块覆盖的第三十三至四十二条。 -/
@[legal_model]
def coveredArticle (n : Nat) : Bool := decide (33 ≤ n ∧ n ≤ 42)

/-- 覆盖区间与边界：共十条，第三十三条、第四十二条在覆盖内，第三十二条、第四十三条
    在覆盖外。 -/
theorem chapter_article_count_and_bounds :
    chapterArticleCount = 10 ∧ coveredArticle 33 = true ∧ coveredArticle 42 = true ∧
      coveredArticle 32 = false ∧ coveredArticle 43 = false := by
  decide

/-! ## 二、第三十三条：船员的范围 -/

/-- 第三十三条的船员识别结构：在船、在船任职、是否担任船长职务。
    是否属于「船上任职人员」是外部事实，以 Bool 承载。 -/
@[legal_auxiliary "第三十三条船员身份的识别结构，三项 Bool 承载在船、任职与船长标识等事实"]
structure Crew where
  /-- 是否在船上。 -/
  onBoard : Bool
  /-- 是否在船上任职。 -/
  serving : Bool
  /-- 是否担任船长职务。 -/
  isMaster : Bool
  deriving DecidableEq, Repr

/-- 第三十三条：船员是包括船长在内的船上一切任职人员。判据为「在船且在船任职」；
    `isMaster` 不排除船员身份，故船长当然是船员。 -/
@[legal_model]
def isCrew (c : Crew) : Bool := c.onBoard && c.serving

/-- 船员身份当且仅当在船且在船任职。 -/
theorem is_crew_iff (c : Crew) : isCrew c = true ↔ c.onBoard = true ∧ c.serving = true := by
  cases c with
  | mk onBoard serving isMaster =>
    cases onBoard <;> cases serving <;> simp [isCrew]

/-- 第三十三条的「包括船长在内」与「一切任职人员」两端：船长计入船员；在船但非任职
    人员（如旅客）不计入船员。 -/
theorem crew_includes_master_and_excludes_non_serving :
    isCrew ⟨true, true, true⟩ = true ∧ isCrew ⟨true, false, true⟩ = false := by
  decide

/-! ## 三、第三十四条：船员适任证书、健康证明与外国籍船员 -/

/-- 船员的国籍。 -/
@[legal_auxiliary "第三十四、三十五条区别适用的国籍枚举，本身不作出法律判断"]
inductive CrewNationality where
  /-- 中国籍船员。 -/
  | chinese
  /-- 外国籍船员。 -/
  | foreign
  deriving DecidableEq, Repr

/-- 第三十四条第一款的两类证书。 -/
@[legal_auxiliary "第三十四条第一款列举的证书种类枚举，本身不作出法律判断"]
inductive CertificateKind where
  /-- 船员适任证书。 -/
  | competency
  /-- 健康证明。 -/
  | health
  deriving DecidableEq, Repr

/-- 第三十四条第一款：中国籍船员应当取得相应的船员适任证书和健康证明；外国籍船员
    不在该款直接要求之内，其适用依第二款转致有关船员管理的法律、行政法规。 -/
@[legal_model]
def certificateRequired (nationality : CrewNationality) (_kind : CertificateKind) : Bool :=
  match nationality with
  | .chinese => true
  | .foreign => false

/-- 第三十四条第一款：中国籍船员的适任证书与健康证明两类证书均在要求之内。 -/
theorem chinese_crew_certificate_requirement :
    ∀ k : CertificateKind, certificateRequired .chinese k = true := by
  intro k
  cases k <;> rfl

/-- 第三十四条第一款不直接覆盖外国籍船员的两类证书；这不等于外国籍船员没有证书
    要求，第二款另行转致。 -/
theorem foreign_crew_certificate_outside_paragraph_one :
    ∀ k : CertificateKind, certificateRequired .foreign k = false := by
  intro k
  cases k <;> rfl

/-- 第三十四、三十五条：具体证书标准由「有关船员管理的法律、行政法规」规定——本模块
    只登记这项授权，不展开下位法内容。 -/
@[legal_model]
def certificateStandardsDelegated : Bool := true

/-- 具体证书标准已登记为下位法授权事项。 -/
theorem certificate_standards_delegated : certificateStandardsDelegated = true := rfl

/-- 第三十四条第二款：外国籍船员在中国籍船舶上工作的，按照有关船员管理的法律、
    行政法规的规定执行。`shipChinese` 表示所服务船舶是否为中国籍船舶。 -/
@[legal_model]
def foreignCrewOnChineseShip (nationality : CrewNationality) (shipChinese : Bool) : Bool :=
  nationality == .foreign && shipChinese

/-- 第三十四条第二款：外国籍船员在中国籍船舶工作受该款覆盖；外国籍船员在非中国籍
    船舶工作不属于该款；中国籍船员不在该款范围。 -/
theorem foreign_crew_on_chinese_ship_covered :
    foreignCrewOnChineseShip .foreign true = true ∧
      foreignCrewOnChineseShip .foreign false = false ∧
      foreignCrewOnChineseShip .chinese true = false := by
  decide

/-! ## 四、第三十五条：国际航行船舶中国籍船员的海员证 -/

/-- 第三十五条：从事国际航行船舶的中国籍船员应当依法持有中华人民共和国海事管理
    机构颁发的海员证和有关证书。要求同时满足中国籍与国际航行两项。 -/
@[legal_model]
def seafarerBookRequired (nationality : CrewNationality) (internationalVoyage : Bool) : Bool :=
  nationality == .chinese && internationalVoyage

/-- 第三十五条：中国籍船员在国际航行船舶上须持有海员证；中国籍船员在国内航行船舶
    上不在该条要求之内；外国籍船员不在该条要求之内。 -/
theorem chinese_international_voyage_seafarer_book :
    seafarerBookRequired .chinese true = true ∧
      seafarerBookRequired .chinese false = false ∧
      seafarerBookRequired .foreign true = false := by
  decide

/-! ## 五、第三十六条：劳动合同与转致条款 -/

/-- 第三十六条第一款：船员用人单位应当依照有关法律、行政法规和我国缔结或者参加的
    有关船员劳动与社会保障国际条约的规定，与船员订立劳动合同。 -/
@[legal_model]
def crewEmploymentContractRequired : Bool := true

/-- 第三十六条第二款：船员的任用和船员劳动与社会保障方面的权利义务，本法没有规定
    的，适用有关法律、行政法规。本模块只登记该转致接口。 -/
@[legal_model]
def crewGapDelegated : Bool := true

/-- 第三十六条：劳动合同订立义务与未规定事项的转致接口同时成立。 -/
theorem labor_contract_and_delegation :
    crewEmploymentContractRequired = true ∧ crewGapDelegated = true := by
  decide

/-! ## 六、第三十七条：船长的管理指挥、命令执行与保护义务 -/

/-- 第三十七条第二款、第四十条并列的船上人员类别：船长、除船长外的船员、旅客、
    其他在船人员。 -/
@[legal_auxiliary "第三十七、四十条区分命令执行与离船次序的船上人员类别枚举，本身不作出法律判断"]
inductive OnboardRole where
  /-- 船长。 -/
  | master
  /-- 除船长外的船员。 -/
  | crewMember
  /-- 旅客。 -/
  | passenger
  /-- 船员、旅客之外的其他在船人员。 -/
  | otherOnboard
  deriving DecidableEq, Repr

/-- 第三十七条第二款：船长在其职权范围内发布的命令，船员、旅客和其他在船人员应当
    执行。`withinAuthority` 是「在职权范围内」这一前提；船长本人为发令者，不在受命
    人员之列。 -/
@[legal_model]
def orderBinds (withinAuthority : Bool) (r : OnboardRole) : Bool :=
  withinAuthority && (r != .master)

/-- 第三十七条第二款：职权范围内的船长命令对船员、旅客和其他在船人员均产生执行
    义务。 -/
theorem order_within_scope_binds_onboard :
    orderBinds true .crewMember = true ∧ orderBinds true .passenger = true ∧
      orderBinds true .otherOnboard = true := by
  decide

/-- 第三十七条第二款的前提限制：不在船长职权范围内的命令，不在本款「应当执行」的
    射程内；该条未规定越权命令的效力，本模块只证成前提的必要性。 -/
theorem order_outside_scope_not_binding :
    orderBinds false .crewMember = false ∧ orderBinds false .passenger = false ∧
      orderBinds false .otherOnboard = false := by
  decide

/-- 第三十七条第三款列举的受保护对象：船舶、在船人员、文件、邮件、货物、其他财产、
    生态环境。 -/
@[legal_auxiliary "第三十七条第三款受保护对象的枚举，本身不作出法律判断"]
inductive ProtectedObject where
  /-- 船舶。 -/
  | ship
  /-- 在船人员。 -/
  | personsOnBoard
  /-- 文件。 -/
  | documents
  /-- 邮件。 -/
  | mail
  /-- 货物。 -/
  | cargo
  /-- 其他财产。 -/
  | otherProperty
  /-- 生态环境（防治船舶污染）。 -/
  | ecologicalEnvironment
  deriving DecidableEq, Repr

/-- 第三十七条第三款：船长应当采取必要措施保护七类对象；`masterProtectionDuty` 对
    第三十七条第三款列举的全部对象均为真。 -/
@[legal_model]
def masterProtectionDuty (o : ProtectedObject) : Bool :=
  match o with
  | .ship => true
  | .personsOnBoard => true
  | .documents => true
  | .mail => true
  | .cargo => true
  | .otherProperty => true
  | .ecologicalEnvironment => true

/-- 第三十七条第三款：七类受保护对象全部在船长保护义务范围之内。 -/
theorem master_protects_all_objects :
    ∀ o : ProtectedObject, masterProtectionDuty o = true := by
  intro o
  cases o <;> rfl

/-! ## 七、第三十八条：禁闭、其他必要措施与案情报告书 -/

/-- 第三十八条第一款：为保障在船人员和船舶的安全，船长有权对在船上涉嫌进行违法
    犯罪活动的人员采取禁闭或者其他必要措施。资格条件是「涉嫌违法犯罪活动」这一外部
    事实，其是否存在以 Bool 参数承载。 -/
@[legal_model]
def masterMayConfine (suspectedOffence : Bool) : Bool := suspectedOffence

/-- 第三十八条第一款：对涉嫌违法犯罪人员，船长有禁闭等必要措施的权限；无此嫌疑时
    该款不授权。 -/
theorem master_confine_power :
    masterMayConfine true = true ∧ masterMayConfine false = false := by
  decide

/-- 第三十八条第二款「由船长和两名以上在船人员签字」与第三十九条「在两名证人的参加
    下」的共同人数门槛：两名以上签名人。判断为 `n ≥ 2`。 -/
@[legal_model]
def twoSignersSufficient (n : Nat) : Bool := decide (2 ≤ n)

/-- 「两名以上」的门槛：两名足够，一名不足。 -/
theorem two_signers_sufficient :
    twoSignersSufficient 2 = true ∧ twoSignersSufficient 1 = false := by
  decide

/-! ## 八、第三十九条：出生、死亡、遗物清单与遗嘱 -/

/-- 第三十九条的船上人生事件：出生或者死亡。 -/
@[legal_auxiliary "第三十九条船上出生或者死亡事件的枚举，本身不作出法律判断"]
inductive VitalEvent where
  /-- 船上出生。 -/
  | birth
  /-- 船上死亡。 -/
  | death
  deriving DecidableEq, Repr

/-- 第三十九条：船长应当将船上发生的出生或者死亡事件记入航海日志。 -/
@[legal_model]
def vitalEventLoggingRequired (e : VitalEvent) : Bool :=
  match e with
  | .birth => true
  | .death => true

/-- 第三十九条：死亡证明书应当附有死者遗物清单；出生证明书无此要求。 -/
@[legal_model]
def deathCertificateInventoryRequired (e : VitalEvent) : Bool := e == .death

/-- 第三十九条：死者有遗嘱的，船长应当予以证明（遗嘱证明义务）。 -/
@[legal_model]
def willAttestationRequired : Bool := true

/-- 第三十九条：出生与死亡两类事件均须记入航海日志；死亡证明书须附遗物清单，
    出生证明书不要求。 -/
theorem vital_records_and_inventory :
    vitalEventLoggingRequired .birth = true ∧ vitalEventLoggingRequired .death = true ∧
      deathCertificateInventoryRequired .death = true ∧
      deathCertificateInventoryRequired .birth = false := by
  decide

/-- 第三十九条：船长对遗嘱的证明义务已登记。 -/
theorem will_attested : willAttestationRequired = true := rfl

/-! ## 九、第四十条：施救、弃船决定与离船次序 -/

/-- 第四十条第一款：船舶发生海上事故，危及在船人员和财产安全时，船长应当组织船员
    和其他在船人员尽力施救。`endangers` 是「危及在船人员和财产安全」这一外部事实。 -/
@[legal_model]
def masterOrganizesRescue (endangers : Bool) : Bool := endangers

/-- 第四十条第一款：危及在船人员和财产安全时船长组织施救；未危及时不触发该款施救
    组织义务。 -/
theorem rescue_duty_when_endangered :
    masterOrganizesRescue true = true ∧ masterOrganizesRescue false = false := by
  decide

/-- 第四十条第一款第二句：在船舶沉没、毁灭不可避免的情况下，船长有权作出弃船决定。
    `sinkingInevitable` 是「沉没、毁灭不可避免」这一外部事实。 -/
@[legal_model]
def masterMayAbandon (sinkingInevitable : Bool) : Bool := sinkingInevitable

/-- 第四十条第一款第二句：沉没、毁灭不可避免时船长有弃船决定权；不具此条件时该句
    不授予弃船决定权。 -/
theorem abandon_only_when_inevitable :
    masterMayAbandon true = true ∧ masterMayAbandon false = false := by
  decide

/-- 第四十条第二款弃船次序的三类人员：旅客、船员（除船长）、船长。 -/
@[legal_auxiliary "第四十条第二款离船次序的三类人员枚举，本身不作出法律判断"]
inductive EvacueeClass where
  /-- 旅客：首先组织安全离船。 -/
  | passenger
  /-- 船员（除船长）：在旅客之后安排离船。 -/
  | crewMember
  /-- 船长：最后离船。 -/
  | master
  deriving DecidableEq, Repr

/-- 第四十条第二款离船次序的秩：旅客 0、船员 1、船长 2，秩小者先离船。 -/
@[legal_model]
def abandonRank (e : EvacueeClass) : Nat :=
  match e with
  | .passenger => 0
  | .crewMember => 1
  | .master => 2

/-- 第四十条第二款的先后关系：a 先于 b 离船，当且仅当 a 的离船秩小于 b。 -/
@[legal_model]
def leavesBefore (a b : EvacueeClass) : Bool := decide (abandonRank a < abandonRank b)

/-- 第四十条第二款的三段严格次序：旅客先于船员，船员先于船长，旅客先于船长。 -/
theorem evacuation_strict_stages :
    leavesBefore .passenger .crewMember = true ∧
      leavesBefore .crewMember .master = true ∧
      leavesBefore .passenger .master = true := by
  decide

/-- 第四十条第二款的两端：船长不先于任何类别（船长最后离船）；同一类别内无先后
    （船员之间不产生「先于」关系，同类可并列离船）。 -/
theorem master_last_and_same_class_tie :
    (∀ x : EvacueeClass, leavesBefore .master x = false) ∧
      leavesBefore .crewMember .crewMember = false := by
  constructor
  · intro x
    cases x <;> decide
  · decide

/-- 第四十条第二款在三类人员上构成全序：任意两类，或者同类，或者一方先于另一方。 -/
theorem evacuation_order_total :
    ∀ a b : EvacueeClass, a = b ∨ leavesBefore a b = true ∨ leavesBefore b a = true := by
  intro a b
  cases a <;> cases b <;> decide

/-- 第四十条第二款离船前应当指挥船员抢救、关闭的对象：航海日志、轮机日志、油类
    记录簿、无线电记录簿、本航次使用过的海图和文件、贵重物品、邮件和现金、关闭油舱
    阀门等设备。 -/
@[legal_auxiliary "第四十条第二款离船前抢救与防污对象的枚举，本身不作出法律判断"]
inductive PreDepartureItem where
  /-- 航海日志。 -/
  | logbook
  /-- 轮机日志。 -/
  | engineLog
  /-- 油类记录簿。 -/
  | oilRecordBook
  /-- 无线电记录簿。 -/
  | radioLogBook
  /-- 本航次使用过的海图和文件。 -/
  | chartsAndDocuments
  /-- 贵重物品。 -/
  | valuables
  /-- 邮件和现金。 -/
  | mailAndCash
  /-- 关闭油舱阀门等设备。 -/
  | closeOilTankValves
  deriving DecidableEq, Repr

/-- 第四十条第二款：离船前船长应当指挥船员尽力抢救上述对象并关闭油舱阀门等设
    备。`preDepartureMeasureDue` 对明文列举的八类对象均为真；法条以「等设备」为例示，
    枚举外对象不在本模型判断之内。 -/
@[legal_model]
def preDepartureMeasureDue (_item : PreDepartureItem) : Bool := true

/-- 第四十条第二款：离船前抢救与防污的八类明文对象均在船长指挥义务范围之内。 -/
theorem pre_departure_measures_due :
    ∀ i : PreDepartureItem, preDepartureMeasureDue i = true := by
  intro i
  cases i <;> rfl

/-! ## 十、第四十一条：引航员不解除船长责任 -/

/-- 第四十一条：船长管理船舶和指挥船舶的责任，不因引航员引领船舶而解除。返回
    「船长责任是否因引航员引领而解除」：引航员在船与否，解除结果为假。 -/
@[legal_model]
def masterCommandResponsibilityDischargedByPilot (_pilotOnBoard : Bool) : Bool := false

/-- 第四十一条：引航员引领船舶不解除船长的管理、指挥责任。 -/
theorem pilot_does_not_discharge_command :
    masterCommandResponsibilityDischargedByPilot true = false := rfl

/-! ## 十一、第四十二条：职务代理与船长继任 -/

/-- 第四十二条第一句：船长在航行中死亡或者因故不能执行职务时，应当由驾驶员中职务
    最高的人代理船长职务。`vacant`、`isDeckOfficer`、`isHighestRanked` 分别为船长
    缺位、具有驾驶员身份、在驾驶员中职务最高三项条件。 -/
@[legal_model]
def mayActAsMaster (vacant : Bool) (isDeckOfficer : Bool) (isHighestRanked : Bool) : Bool :=
  vacant && isDeckOfficer && isHighestRanked

/-- 第四十二条第一句：船长缺位时，驾驶员中职务最高者可代理船长职务；并非职务最高
    者，或者船长并未缺位时，不在该句授权之内。 -/
theorem highest_deck_officer_may_act :
    mayActAsMaster true true true = true ∧
      mayActAsMaster true true false = false ∧
      mayActAsMaster false true true = false := by
  decide

/-- 第四十二条第二句：在下一个港口开航前，船舶所有人、船舶经营人或者船舶管理人应当
    指派新船长接任。`vacant` 表示船长缺位事由的存在。 -/
@[legal_model]
def newMasterRequiredBeforeNextDeparture (vacant : Bool) : Bool := vacant

/-- 第四十二条第二句：船长缺位时应当在下一个港口开航前指派新船长；无缺位事由时不
    触发此项指派义务。 -/
theorem new_master_before_next_departure :
    newMasterRequiredBeforeNextDeparture true = true ∧
      newMasterRequiredBeforeNextDeparture false = false := by
  decide

/-! ## 十二、法源登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第三十三条的原文与版本定位。引文逐字取自 `corpus/maritime_law.md`；本模块以
    本条为船员定义的锚点，作为主法源。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 33, "0"⟩
  quotation := "船员，是指包括船长在内的船上一切任职人员。"

/-- 第三十四条的原文：船员适任证书、健康证明与外国籍船员在中国籍船舶工作的适用。 -/
@[legal_source] def statuteText34 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 34, "0"⟩
  quotation := "中国籍船员应当依照有关船员管理的法律、行政法规的规定取得相应的船员适任证书和健康证明。\n外国籍船员在中国籍船舶上工作的，按照有关船员管理的法律、行政法规的规定执行。"

/-- 第三十五条的原文：国际航行船舶中国籍船员的海员证与有关证书。 -/
@[legal_source] def statuteText35 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 35, "0"⟩
  quotation := "从事国际航行船舶的中国籍船员，应当依法持有中华人民共和国海事管理机构颁发的海员证和有关证书。"

/-- 第三十六条的原文：劳动合同与船员劳动社会保障事项的转致。 -/
@[legal_source] def statuteText36 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 36, "0"⟩
  quotation := "船员用人单位应当依照有关法律、行政法规和中华人民共和国缔结或者参加的有关船员劳动与社会保障国际条约的规定，与船员订立劳动合同。\n船员的任用和船员劳动与社会保障方面的权利义务，本法没有规定的，适用有关法律、行政法规的规定。"

/-- 第三十七条的原文：船长的管理指挥、命令执行与保护义务。 -/
@[legal_source] def statuteText37 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 37, "0"⟩
  quotation := "船长负责管理和指挥船舶。\n船长在其职权范围内发布的命令，船员、旅客和其他在船人员应当执行。\n船长应当采取必要的措施，保护船舶和在船人员、文件、邮件、货物以及其他财产，防治船舶污染生态环境。"

/-- 第三十八条的原文：船长禁闭、其他必要措施与案情报告书。 -/
@[legal_source] def statuteText38 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 38, "0"⟩
  quotation := "为保障在船人员和船舶的安全，船长有权对在船上涉嫌进行违法犯罪活动的人员采取禁闭或者其他必要措施，并防止其隐匿、毁灭、伪造证据。\n船长采取前款措施，应当制作案情报告书，由船长和两名以上在船人员签字，连同涉嫌违法犯罪活动的人员送交有关机关处理。"

/-- 第三十九条的原文：出生、死亡记录、遗物清单与遗嘱。 -/
@[legal_source] def statuteText39 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 39, "0"⟩
  quotation := "船长应当将船上发生的出生或者死亡事件记入航海日志，并在两名证人的参加下制作证明书。死亡证明书应当附有死者遗物清单。死者有遗嘱的，船长应当予以证明。死亡证明书和遗嘱由船长负责保管，并送交家属或者有关方面。"

/-- 第四十条的原文：海上事故施救、弃船决定与离船次序。 -/
@[legal_source] def statuteText40 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 40, "0"⟩
  quotation := "船舶发生海上事故，危及在船人员和财产安全时，船长应当组织船员和其他在船人员尽力施救。在船舶沉没、毁灭不可避免的情况下，船长有权作出弃船决定。\n弃船时，船长应当采取一切措施，首先组织旅客安全离船，然后安排船员离船，船长应当最后离船。在离船前，船长应当指挥船员尽力抢救航海日志、轮机日志、油类记录簿、无线电记录簿、本航次使用过的海图和文件，以及贵重物品、邮件和现金，指挥船员关闭油舱阀门等设备以防止或者减少污染发生。"

/-- 第四十一条的原文：引航员引领不解除船长责任。 -/
@[legal_source] def statuteText41 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 41, "0"⟩
  quotation := "船长管理船舶和指挥船舶的责任，不因引航员引领船舶而解除。"

/-- 第四十二条的原文：船长缺位时的职务代理与下一港口开航前指派新船长。 -/
@[legal_source] def statuteText42 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 42, "0"⟩
  quotation := "船长在航行中死亡或者因故不能执行职务时，应当由驾驶员中职务最高的人代理船长职务；在下一个港口开航前，船舶所有人、船舶经营人或者船舶管理人应当指派新船长接任。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (abandonRank, certificateRequired, certificateStandardsDelegated, chapterArticleCount,
   coveredArticle, crewEmploymentContractRequired, crewGapDelegated,
   deathCertificateInventoryRequired, foreignCrewOnChineseShip, isCrew, leavesBefore,
   masterCommandResponsibilityDischargedByPilot, masterMayAbandon, masterMayConfine,
   masterOrganizesRescue, masterProtectionDuty, mayActAsMaster,
   newMasterRequiredBeforeNextDeparture, orderBinds, preDepartureMeasureDue,
   seafarerBookRequired, twoSignersSufficient, vitalEventLoggingRequired,
   willAttestationRequired)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。模型值是
    `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic, .purposive]
      conclusion := "本模块核验海商法第三章船员（第三十三至四十二条）：船员是包括船长在内的船上一切任职人员（33）；中国籍船员应当依照有关船员管理的法律、行政法规取得适任证书和健康证明，外国籍船员在中国籍船舶工作的依有关船员管理的法律、行政法规执行（34）；国际航行船舶的中国籍船员应当依法持有海事管理机构颁发的海员证和有关证书（35）；船员用人单位应当依照有关法律、行政法规和国际条约与船员订立劳动合同，船员任用和劳动社会保障事项本法没有规定的适用有关法律、行政法规（36）；船长负责管理和指挥船舶，其职权范围内发布的命令船员、旅客和其他在船人员应当执行，并应当采取必要措施保护船舶、在船人员、文件、邮件、货物、其他财产并防治船舶污染生态环境（37）；船长对船上涉嫌违法犯罪人员有权采取禁闭或者其他必要措施并防止隐匿、毁灭、伪造证据，采取后应当制作由船长和两名以上在船人员签字的案情报告书并送交有关机关（38）；船长应当将船上出生或者死亡事件记入航海日志，在两名证人参加下制作证明书，死亡证明书附遗属遗物清单，遗嘱由船长证明并保管、送交家属或者有关方面（39）；船舶发生海上事故危及在船人员和财产安全时船长应当组织施救，沉没、毁灭不可避免时有权作出弃船决定，弃船时首先组织旅客安全离船、然后安排船员离船、船长最后离船，离船前应当指挥船员抢救航海日志等文件、贵重物品、邮件和现金并关闭油舱阀门等设备（40）；船长管理船舶和指挥船舶的责任不因引航员引领船舶而解除（41）；船长在航行中死亡或者因故不能执行职务时，由驾驶员中职务最高的人代理船长职务，在下一个港口开航前船舶所有人、船舶经营人或者船舶管理人应当指派新船长接任（42）"
      scopeNote := "覆盖第三十三至四十二条共 10 条（第一节一般规定 33 至 36，第二节船长 37 至 42）。船员的识别以「在船且在船任职」两项 Bool 事实经 isCrew 判断，船长标识不排除船员身份；是否属于任职人员是外部事实。「涉嫌进行违法犯罪活动」「必要措施」「职权范围」「有关方面」「家属」「沉没、毁灭不可避免」「危及在船人员和财产安全」等属事实认定或者须由其他规范界定，以 Bool 参数或枚举承载，不展开认定程序。**授权下位法（delegation）**：第 34、35 条的具体证书标准、取得条件与签发查验规则由「有关船员管理的法律、行政法规」规定，第 36 条船员任用与劳动社会保障事项本法未规定的适用其他法律、行政法规；本模块只设接口，不展开下位法内容。**弃船次序**：第 40 条第二款在旅客、船员（除船长）、船长三类之间构成严格全序（秩 0、1、2），同一类别内部未规定先后，故个体层面为偏序、同类并列；船长最后离船不因职务代理或者引航员在船而改变。**代理规则的边界与解释空白**：第三章只规定第 42 条船长缺位时由驾驶员中职务最高者代理船长职务这一法定职务代理，未规定船长对外代表船东订立商业合同的一般权限、委托代理、表见代理或者越权代理的效力；船长代表船东订立救助合同的特别权限见第一百八十四条，属 MaritimeSalvage 模块，不在本模块法源登记之内，本章不创设一般商业代理权。第 38 条「其他必要措施」、第 37 条「职权范围」的边界亦留待解释。"
      supporting :=
        [⟨statuteText34, .relatedProvision, "第三十四条提供船员适任证书、健康证明与外国籍船员在中国籍船舶工作的适用规则"⟩,
         ⟨statuteText35, .relatedProvision, "第三十五条提供国际航行船舶中国籍船员的海员证与有关证书要求"⟩,
         ⟨statuteText36, .relatedProvision, "第三十六条提供劳动合同义务与船员劳动社会保障事项的转致"⟩,
         ⟨statuteText37, .relatedProvision, "第三十七条提供船长管理指挥权、命令执行范围与保护义务"⟩,
         ⟨statuteText38, .relatedProvision, "第三十八条提供船长禁闭等必要措施权与两名以上签字报告书要求"⟩,
         ⟨statuteText39, .relatedProvision, "第三十九条提供出生死亡记录、遗物清单与遗嘱证明义务"⟩,
         ⟨statuteText40, .relatedProvision, "第四十条提供施救义务、弃船决定权与旅客先于船员、船长最后的离船次序"⟩,
         ⟨statuteText41, .relatedProvision, "第四十一条提供引航员引领不解除船长责任规则"⟩,
         ⟨statuteText42, .relatedProvision, "第四十二条提供船长缺位时的职务代理与下一港口开航前指派新船长规则"⟩]
      assumptions := ["Crew 结构以 onBoard、serving 两项 Bool 承载「在船」与「在船任职」事实，isMaster 记录船长职务标识；任职人员身份由外部事实核定",
        "orderBinds 的 withinAuthority 表示「在船长职权范围内」这一前提，职权范围的具体边界不在本章展开",
        "masterMayConfine 的 suspectedOffence 表示「在船上涉嫌进行违法犯罪活动」这一条件，是否涉嫌由外部认定",
        "twoSignersSufficient 以 Nat 表示签字人或者证人人数，门槛为 n ≥ 2，两项规则共用同一门槛",
        "masterOrganizesRescue 的 endangers 表示「危及在船人员和财产安全」；masterMayAbandon 的 sinkingInevitable 表示「沉没、毁灭不可避免」",
        "abandonRank 对旅客、船员（除船长）、船长分别取 0、1、2，leavesBefore 以秩小者先离船；同类内部不排序",
        "preDepartureMeasureDue 对第四十条第二款明文列举的八类对象为真；「等设备」为示例，枚举外对象不作判断",
        "第四十二条 mayActAsMaster 的三项 Bool 分别表示船长缺位、驾驶员身份、驾驶员中职务最高，仅建模法定职务代理，不扩展到对外商业代理"]
      externalFacts := ["各人员是否在船、是否在船任职、是否担任船长职务，是否属于第三十三条的船上任职人员",
        "船员国籍、所服务船舶是否为中国籍、航次是否属于国际航行",
        "是否已经取得船员适任证书、健康证明，是否持有海事管理机构颁发的海员证和有关证书（证书实质标准由下位法核定）",
        "船员用人单位是否已依照有关法律、行政法规和国际条约与船员订立劳动合同",
        "船长发布的命令是否在其职权范围内，在船人员属于船员、旅客还是其他在船人员",
        "船上人员是否涉嫌进行违法犯罪活动，是否有隐匿、毁灭、伪造证据的风险，是否采取禁闭或者其他必要措施",
        "签字人或者证人人数是否达到两名以上，出生或者死亡事件是否发生在船上，死者是否有遗属遗物清单、是否有遗嘱",
        "海上事故是否危及在船人员和财产安全，船舶沉没、毁灭是否不可避免",
        "弃船时旅客、船员、船长各自离船的时间，离船前是否指挥抢救了第四十条第二款列举的文件、财产和现金，是否关闭油舱阀门等设备",
        "是否有引航员引领船舶",
        "船长是否在航行中死亡或者因故不能执行职务，代理船长职务者是否为驾驶员中职务最高的人，是否在下一个港口开航前指派新船长"]
      }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCrew

import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeBasic — 海商法总则、涉外关系的法律适用与附则

来源：`corpus/maritime_law.md`（2025-10-28 修订本，2026-05-01 施行）。
本模块覆盖第一章「总则」（第一至六条，6 条）、第十五章「涉外关系的法律适用」
（第二百九十五至三百零五条，11 条）与第十六章「附则」（第三百零六至三百一十条，5 条），
共 22 条。语料的实际分章口径是：第十五章 295 至 305、第十六章 306 至 310，
不是「涉外 295 至 306」；第三百零六条（计算单位）虽然位于附则，其 SDR 换算与
基准日枚举已由 `MaritimeCore.lean` 建模，本模块 `import` 复用，不重复定义。

## 一、总则（第一至六条）

1. **第一条**：五个立法目的（海上运输关系、船舶关系、当事人各方合法权益、海洋生态环境
   保护、海上运输和经济贸易高质量发展）以 `LegislativeAim` 枚举登记。
2. **第二条**：海上运输是海上货物运输与海上旅客运输，包括海江之间、江海之间的直达运输。
   `isSeaCarriage` 以运输区段判据：全程海上、海江之间直达、江海之间直达均算；
   纯内河（不含海上区段）不算。货物与旅客两类都是海上运输。
3. **第三条**：船舶是海船和其他海上移动式装置，**排除**用于军事的、政府公务的船舶和
   20 总吨以下的小型船艇；船舶包括船舶属具。`Ship` 结构承载五项事实，`isShip` 判据为
   （海船或其它海上移动式装置）且非军事且非政府公务且总吨位 > 20。属具不是判据的
   输入：有无属具不改变船舶身份（`tackle_does_not_change_status`）。「20 总吨以下」
   按《民法典》第一千二百五十九条「以上、以下包含本数」的通例，20 总吨本身属于小型
   船艇而排除；19 总吨同属排除范围，21 总吨起才可能计入船舶。本模型不另设独立的
   「小型船艇」事实参数，而是按总吨位口径把「20 总吨以下的小型船艇」给定为
   `grossTonnage ≤ 20`。**这是全法的基础类型**：本模块给出 `Ship` 与 `isShip` 的权威定义，
   其余海商法模块各自以 Bool 事实承载船舶要件，本批次未改它们。
4. **第四条**：船舶经依法登记取得中华人民共和国国籍，有权悬挂中华人民共和国国旗航行；
   未依法悬挂中国国旗或者违法悬挂其他国家、地区或者组织的旗帜航行的，由有关机关责令
   改正并依法追究法律责任。`mayFlyChineseFlag` 只以登记为判据（「有权」，不是「应当」）；
   `flagBreach` 取「中国籍未依法悬挂中国国旗」或「违法悬挂他国旗」的析取。
5. **第五条**：中华人民共和国港口之间的海上运输和拖航由中国籍船舶经营，法律、行政法规
   另有规定的除外；外国籍船舶非经国务院交通运输主管部门依法批准不得经营。运输与拖航
   同受该条约束，故 `CoastalTradeFacts` 不区分两者。
6. **第六条**：国务院交通运输主管部门、有关地方人民政府及其交通运输主管部门。

## 二、涉外关系的法律适用（第二百九十五至三百零五条）

冲突规范建成 `LegalSystem`（法域枚举）与一组选择函数：
- 合同准据法：选择自由（法律另有规定除外）＋未选择时最密切联系地；装货港或者卸货港
  在境内的国际海上货物运输合同强制适用第四章（295）；
- 所有权：船旗国法，船旗变更后新船旗国法（光船租赁引起的变更除外）；建造中船舶已登记
  适用登记国、未登记适用建造地（296）；
- 抵押权：船旗国法；光船租赁以前或者期间设立的适用原船舶登记国法；建造中同上（297）；
- 优先权适用法院地法（298）；留置权适用被留置地法（299）；三者相互间受偿顺序适用
  法院地法（300）；
- 碰撞责任：当事人协议优先；否则同一国籍船舶之间适用船旗国法、公海碰撞适用法院地法、
  一般适用侵权行为地法（301）。同一国籍与公海两个连结点可能重叠时按特别规则优先，
  见 scopeNote 的解释口径；
- 共同海损：理算适用理算地法（302 第一款）；分摊请求有协议按协议，无协议适用航程
  终止地法（302 第二款）；
- 海事赔偿责任限制适用法院地法（303）；船舶油污损害责任适用损害结果发生地法（304）；
- 适用外国法律不得损害中华人民共和国公共利益（305，公共秩序保留）。

## 三、附则（第三百零六至三百一十条）

- **第三百零六条**：计算单位为国际货币基金组织规定的特别提款权，人民币数额按法院判决
  之日、仲裁机构裁决之日或者当事人协议之日 IMF 发布的 SDR 对人民币汇率换算。换算函数
  `sdrToRmbFen`、汇率结构 `SdrRate`、基准日枚举 `ConversionDate` 均在 `MaritimeCore`；
  本模块只登记基准日列表 `sdrBaseDays` 并复用 `MaritimeCore.sdr_add` 的可加性与
  `MaritimeCore.calc_unit_is_sdr`。
- **第三百零七条**：条约优先——中国缔结或者参加的国际条约与本法有不同规定时适用条约，
  但中国声明保留的条款除外；法律与条约都没有规定的可以适用国际惯例，国际惯例不得
  损害公共利益。
- **第三百零八条**：国家支持国际海运事务合作；对在海上运输和船舶建造领域对我国采取
  歧视性禁止、限制或者其他类似措施的国家或者地区，可以根据实际情况采取相应措施。
- **第三百零九条**：船舶所有人、船舶经营人、船舶管理人或者船舶承租人等作为会员自愿
  组成互保组织，按章程收取会费，对会员在船舶营运中发生的损失、产生的责任或者支付的
  费用承担赔偿责任。
- **第三百一十条**：本法自 2026 年 5 月 1 日起施行。

## 四、建模边界与解释空白

- 条文中的「海上移动式装置」「用于军事的、政府公务的」「歧视性的」「实际情况」等，
  属事实认定或者由其他规范界定，以 Bool 参数承载，不展开认定程序。
- 本模块只建模冲突规范，不创设冲突规范之外的程序规则（管辖、承认执行、外国法查明）——
  海商法第十五章没有规定外国法查明不能时的处理，属于解释空白。
- 第三百零六条的换算在 `MaritimeCore`，本模块不重复建。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeBasic

/-! ## 覆盖范围 -/

/-- 本模块覆盖的条文数量：总则 6 条 + 涉外关系法律适用 11 条 + 附则 5 条 = 22 条。 -/
@[legal_model] def coveredArticleCount : Nat := 22

/-- 覆盖判据：第一至六条与第二百九十五至三百一十条。 -/
@[legal_model] def coveredArticle (n : Nat) : Bool :=
  decide (1 ≤ n ∧ n ≤ 6) || decide (295 ≤ n ∧ n ≤ 310)

/-- 覆盖判据的展开：覆盖第一至六条与第二百九十五至三百一十条，两段都不含相邻条号。 -/
theorem covered_article_iff (n : Nat) :
    coveredArticle n = true ↔ (1 ≤ n ∧ n ≤ 6) ∨ (295 ≤ n ∧ n ≤ 310) := by
  simp [coveredArticle, Bool.or_eq_true, decide_eq_true_eq]

/-- 覆盖计数为 22 条，且两段的四个端点都在覆盖内、相邻条号都在覆盖外。 -/
theorem coverage_boundaries :
    coveredArticleCount = 22 ∧
      coveredArticle 1 = true ∧ coveredArticle 6 = true ∧ coveredArticle 7 = false ∧
      coveredArticle 294 = false ∧ coveredArticle 295 = true ∧ coveredArticle 310 = true ∧
      coveredArticle 311 = false := by decide

/-! ## 第一章 总则（第一至六条） -/

/-! ### 第一条 立法目的 -/

/-- 第一条所列立法目的的五个维度。 -/
@[legal_auxiliary "第一条立法目的的枚举，本身不作出法律判断"]
inductive LegislativeAim where
  /-- 调整海上运输关系。 -/
  | carriageRelation
  /-- 调整船舶关系。 -/
  | shipRelation
  /-- 保护当事人各方合法权益。 -/
  | partyRights
  /-- 加强海洋生态环境保护。 -/
  | marineEcology
  /-- 促进海上运输和经济贸易高质量发展。 -/
  | qualityDevelopment
  deriving DecidableEq, Repr

/-- 第一条的立法目的清单，五项俱全。 -/
@[legal_model] def legislativeAims : List LegislativeAim :=
  [.carriageRelation, .shipRelation, .partyRights, .marineEcology, .qualityDevelopment]

/-- 立法目的清单恰为五项，且每一项都在清单内。 -/
theorem legislative_aims_recorded :
    legislativeAims =
        [.carriageRelation, .shipRelation, .partyRights, .marineEcology, .qualityDevelopment] ∧
      legislativeAims.length = 5 := ⟨rfl, rfl⟩

/-! ### 第二条 海上运输的定义 -/

/-- 第二条的运输对象：海上货物运输与海上旅客运输。 -/
@[legal_auxiliary "第二条海上运输对象的枚举，本身不作出法律判断"]
inductive CarriageKind where
  /-- 海上货物运输。 -/
  | goods
  /-- 海上旅客运输。 -/
  | passenger
  deriving DecidableEq, Repr

/-- 第二条的运输区段：全程海上、海江之间直达、江海之间直达、纯内河（无海上区段）。 -/
@[legal_auxiliary "第二条运输区段的枚举，本身不作出法律判断"]
inductive CarriageRoute where
  /-- 全程海上运输。 -/
  | seaOnly
  /-- 海江之间的直达运输（由海入江）。 -/
  | seaToRiverDirect
  /-- 江海之间的直达运输（由江入海）。 -/
  | riverToSeaDirect
  /-- 纯内河运输，不含海上区段。 -/
  | inlandOnly
  deriving DecidableEq, Repr

/-- 海上运输的构成：运输对象与运输区段。 -/
@[legal_auxiliary "第二条海上运输构成的承载结构，本身不作出法律判断"]
structure SeaCarriage where
  /-- 运输对象：货物或者旅客。 -/
  kind : CarriageKind
  /-- 运输区段。 -/
  route : CarriageRoute
  deriving DecidableEq, Repr

/-- 第二条的判据：海上货物运输与海上旅客运输，包括海江之间、江海之间的直达运输。
    纯内河（不含海上区段）不落入「本法所称海上运输」。 -/
@[legal_model] def isSeaCarriage (c : SeaCarriage) : Bool :=
  match c.route with
  | .seaOnly => true
  | .seaToRiverDirect => true
  | .riverToSeaDirect => true
  | .inlandOnly => false

/-- 海上运输判据的展开：恰在非纯内河的三个区段上为真。 -/
theorem is_sea_carriage_iff (c : SeaCarriage) :
    isSeaCarriage c = true ↔ c.route ≠ .inlandOnly := by
  cases c with
  | mk kind route =>
    cases route <;> simp [isSeaCarriage]

/-- 第二条两类运输对象——货物与旅客——在全程海上时都是海上运输。 -/
theorem goods_and_passenger_both_sea_carriage :
    isSeaCarriage ⟨.goods, .seaOnly⟩ = true ∧
      isSeaCarriage ⟨.passenger, .seaOnly⟩ = true := by decide

/-- 海江之间、江海之间的直达运输都算海上运输；纯内河运输不算。 -/
theorem direct_and_inland_routes :
    isSeaCarriage ⟨.goods, .seaToRiverDirect⟩ = true ∧
      isSeaCarriage ⟨.goods, .riverToSeaDirect⟩ = true ∧
      isSeaCarriage ⟨.passenger, .seaToRiverDirect⟩ = true ∧
      isSeaCarriage ⟨.passenger, .riverToSeaDirect⟩ = true ∧
      isSeaCarriage ⟨.goods, .inlandOnly⟩ = false ∧
      isSeaCarriage ⟨.passenger, .inlandOnly⟩ = false := by decide

/-! ### 第三条 船舶的定义 -/

/-- 船舶的构成事实：海船或者其他海上移动式装置、军事用途、政府公务用途、总吨位、属具。 -/
@[legal_auxiliary "第三条船舶构成事实的承载结构，本身不作出法律判断"]
structure Ship where
  /-- 是否为海船。 -/
  isSeaGoing : Bool
  /-- 是否为其他海上移动式装置（如海上钻井平台等）。 -/
  isOtherMobileMarineUnit : Bool
  /-- 是否用于军事。 -/
  military : Bool
  /-- 是否政府公务。 -/
  governmentService : Bool
  /-- 总吨。 -/
  grossTonnage : Nat
  /-- 是否随船备有船舶属具。 -/
  hasTackle : Bool
  deriving DecidableEq, Repr

/-- 第三条的判据：海船和其他海上移动式装置，但用于军事的、政府公务的船舶和 20 总吨以下的
    小型船艇除外。总吨位 > 20 才可能构成船舶（「20 总吨以下」含本数，排除 20 及以下，
    21 总吨起才可能计入；小型船艇按总吨位口径给定）。 -/
@[legal_model] def isShip (s : Ship) : Bool :=
  (s.isSeaGoing || s.isOtherMobileMarineUnit) && !s.military && !s.governmentService &&
    20 < s.grossTonnage

/-- 第三条判据的展开：海船或者其它海上移动式装置，非军事、非政府公务且总吨位 > 20。 -/
theorem is_ship_iff (s : Ship) :
    isShip s = true ↔
      (s.isSeaGoing = true ∨ s.isOtherMobileMarineUnit = true) ∧
        s.military = false ∧ s.governmentService = false ∧ 20 < s.grossTonnage := by
  simp [isShip, and_assoc]

/-- 海船与其他海上移动式装置都构成船舶（非军事、非公务、总吨位超过 20）。 -/
theorem sea_going_and_mobile_units_are_ships :
    isShip ⟨true, false, false, false, 100, false⟩ = true ∧
      isShip ⟨false, true, false, false, 50, false⟩ = true := by decide

/-- 军事船舶与政府公务船舶被排除；纯内河船舶（既非海船也非海上移动式装置）不属本条船舶。 -/
theorem military_government_and_inland_excluded :
    isShip ⟨true, false, true, false, 100, false⟩ = false ∧
      isShip ⟨true, false, false, true, 100, false⟩ = false ∧
      isShip ⟨false, false, false, false, 100, false⟩ = false := by decide

/-- 吨位临界：19、20 总吨的小型船艇均被排除（「以下」含本数），21 总吨起才属船舶。 -/
theorem tonnage_threshold :
    isShip ⟨true, false, false, false, 19, false⟩ = false ∧
      isShip ⟨true, false, false, false, 20, false⟩ = false ∧
      isShip ⟨true, false, false, false, 21, false⟩ = true := by decide

/-- 船舶包括船舶属具：有无属具不改变 `isShip` 的结论。 -/
theorem tackle_does_not_change_status (s : Ship) :
    isShip { s with hasTackle := true } = isShip { s with hasTackle := false } := rfl

/-! ### 第四条 国籍与国旗 -/

/-- 船舶国籍与挂旗事实：是否经依法登记取得中国国籍、是否依法悬挂中国国旗、
    是否违法悬挂其他国家、地区或者组织的旗帜。 -/
@[legal_auxiliary "第四条国籍与挂旗事实的承载结构，本身不作出法律判断"]
structure FlagFacts where
  /-- 是否经依法登记取得中华人民共和国国籍。 -/
  registeredInChina : Bool
  /-- 是否依法悬挂中华人民共和国国旗航行。 -/
  fliesChineseFlagLawfully : Bool
  /-- 是否违法悬挂其他国家、地区或者组织的旗帜航行。 -/
  fliesOtherFlagUnlawfully : Bool
  deriving DecidableEq, Repr

/-- 第四条第一款：经依法登记取得中华人民共和国国籍的船舶，有权悬挂中华人民共和国国旗航行。 -/
@[legal_model] def mayFlyChineseFlag (f : FlagFacts) : Bool := f.registeredInChina

/-- 第四条第二款：中国籍船舶未依法悬挂中国国旗，或者任何船舶违法悬挂其他国家、地区或者
    组织的旗帜航行的，构成违反（由有关机关责令改正并依法追究法律责任）。 -/
@[legal_model] def flagBreach (f : FlagFacts) : Bool :=
  (f.registeredInChina && !f.fliesChineseFlagLawfully) || f.fliesOtherFlagUnlawfully

/-- 登记即有权悬挂国旗：登记与「有权悬挂」同一判据，名录外不产生该权利。 -/
theorem registered_ship_has_flag_right (f : FlagFacts) :
    mayFlyChineseFlag f = true ↔ f.registeredInChina = true := Iff.rfl

/-- 依法悬挂中国国旗不构成违反；未依法悬挂中国国旗或者违法悬挂他国旗帜构成违反。 -/
theorem flag_breach_rule :
    flagBreach ⟨true, true, false⟩ = false ∧
      flagBreach ⟨true, false, false⟩ = true ∧
      flagBreach ⟨true, true, true⟩ = true ∧
      flagBreach ⟨false, false, false⟩ = false := by decide

/-! ### 第五条 港口之间的运输和拖航 -/

/-- 船舶的国籍分类。 -/
@[legal_auxiliary "国籍分类的枚举，本身不作出法律判断"]
inductive ShipNationality where
  /-- 依法取得中华人民共和国国籍。 -/
  | chinese
  /-- 外国籍。 -/
  | foreign
  deriving DecidableEq, Repr

/-- 第五条经营资格事实：船舶国籍、法律或者行政法规是否另有规定、外国籍船舶是否经
    国务院交通运输主管部门依法批准。 -/
@[legal_auxiliary "第五条经营资格事实的承载结构，本身不作出法律判断"]
structure CoastalTradeFacts where
  /-- 船舶国籍。 -/
  nationality : ShipNationality
  /-- 是否存在法律、行政法规另有规定的除外情形（第一款但书）。 -/
  statuteException : Bool
  /-- 是否经国务院交通运输主管部门依法批准（第二款，针对外国籍船舶）。 -/
  transportMinistryApproval : Bool
  deriving DecidableEq, Repr

/-- 第五条：中华人民共和国港口之间的海上运输和拖航，由中国籍船舶经营；法律、行政法规
    另有规定的除外；外国籍船舶须经国务院交通运输主管部门依法批准。 -/
@[legal_model] def mayOperateDomesticPortTrade (f : CoastalTradeFacts) : Bool :=
  match f.nationality with
  | .chinese => true
  | .foreign => f.statuteException || f.transportMinistryApproval

/-- 中国籍船舶经营国内港口间运输和拖航；外国籍船舶未经批准且无法律、行政法规例外时不得经营。 -/
theorem coastal_trade_rule :
    mayOperateDomesticPortTrade ⟨.chinese, false, false⟩ = true ∧
      mayOperateDomesticPortTrade ⟨.foreign, false, false⟩ = false := by decide

/-- 外国籍船舶经国务院交通运输主管部门依法批准，或者法律、行政法规另有规定的，可以经营。 -/
theorem foreign_ship_permitted_by_approval_or_exception :
    mayOperateDomesticPortTrade ⟨.foreign, false, true⟩ = true ∧
      mayOperateDomesticPortTrade ⟨.foreign, true, false⟩ = true := by decide

/-! ### 第六条 主管机关 -/

/-- 第六条规定的监督管理主体。 -/
@[legal_auxiliary "第六条监督管理主体的枚举，本身不作出法律判断"]
inductive SupervisoryAuthority where
  /-- 国务院交通运输主管部门。 -/
  | stateCouncilTransportDepartment
  /-- 有关地方人民政府。 -/
  | localPeopleGovernment
  /-- 有关地方人民政府的交通运输主管部门。 -/
  | localTransportDepartment
  deriving DecidableEq, Repr

/-- 第六条的监督管理主体清单。 -/
@[legal_model] def supervisoryAuthorities : List SupervisoryAuthority :=
  [.stateCouncilTransportDepartment, .localPeopleGovernment, .localTransportDepartment]

/-- 监督管理主体共三类，地方交通运输主管部门在列，三者均依法实施监督管理。 -/
theorem supervisory_authorities_recorded :
    supervisoryAuthorities =
        [.stateCouncilTransportDepartment, .localPeopleGovernment, .localTransportDepartment] ∧
      supervisoryAuthorities.length = 3 ∧
      .localTransportDepartment ∈ supervisoryAuthorities := by decide

/-! ## 第十五章 涉外关系的法律适用（第二百九十五至三百零五条） -/

/-- 冲突规范所指向的法域（连结点）。 -/
@[legal_auxiliary "冲突规范连结点的枚举，本身不作出法律判断"]
inductive LegalSystem where
  /-- 船旗国法律。 -/
  | flagState
  /-- 法院地法律。 -/
  | courtSeat
  /-- 侵权行为地法律。 -/
  | tortPlace
  /-- 共同海损理算地法律。 -/
  | adjustmentPlace
  /-- 航程终止地法律。 -/
  | voyageTerminus
  /-- 油污损害结果发生地法律。 -/
  | oilDamagePlace
  /-- 登记国法律。 -/
  | registrationState
  /-- 船舶建造地法律。 -/
  | constructionPlace
  /-- 船舶被留置地法律。 -/
  | lienPlace
  /-- 与合同有最密切联系的国家的法律。 -/
  | closestConnection
  /-- 船旗变更后的新船旗国法律。 -/
  | newFlagState
  /-- 原船舶登记国法律。 -/
  | originalRegistrationState
  deriving DecidableEq, Repr

/-! ### 第二百九十五条 合同的法律适用 -/

/-- 第二百九十五条第一款前半：合同当事人可以选择合同适用的法律，但法律另有规定的除外。 -/
@[legal_model] def partyChoiceRespected (statuteSpecialRule : Bool) : Bool := !statuteSpecialRule

/-- 第二百九十五条第一款后半：合同当事人没有选择的，适用与合同有最密切联系的国家的法律。 -/
@[legal_model] def contractDefaultLaw : LegalSystem := .closestConnection

/-- 当事人选择在无特别规定时有效、有特别规定时除外；未选择时适用最密切联系地法律。 -/
theorem party_choice_and_closest_connection :
    partyChoiceRespected false = true ∧
      partyChoiceRespected true = false ∧
      contractDefaultLaw = .closestConnection := by decide

/-- 第二百九十五条第二款：装货港或者卸货港位于中华人民共和国境内的国际海上货物运输合同，
    适用本法第四章的规定。 -/
@[legal_model] def chapterFourApplies (loadPortInChina dischargePortInChina
    internationalCarriage : Bool) : Bool :=
  (loadPortInChina || dischargePortInChina) && internationalCarriage

/-- 装货港或者卸货港在境内的国际海上货物运输合同适用第四章；两者均在境外或者不是国际
    海上货物运输合同时不落入该款。 -/
theorem domestic_port_international_carriage_applies_chapter_four :
    chapterFourApplies true false true = true ∧
      chapterFourApplies false true true = true ∧
      chapterFourApplies false false true = false ∧
      chapterFourApplies true true false = false := by decide

/-! ### 第二百九十六条 船舶所有权 -/

/-- 第二百九十六条第一款、第二款：船舶所有权适用船旗国法律；船旗发生变更的，变更后的
    船舶所有权适用新船旗国法律，但是光船租赁引起的船旗变更除外（仍适用原船旗国法律）。 -/
@[legal_model] def ownershipAfterFlagChange (flagChanged : Bool)
    (causedByBareboatCharter : Bool) : LegalSystem :=
  if flagChanged && !causedByBareboatCharter then .newFlagState else .flagState

/-- 船旗变更（非光船租赁引起）适用新船旗国法；光船租赁引起的变更与未变更都适用原船旗国法。 -/
theorem ownership_flag_change_rule :
    ownershipAfterFlagChange true false = .newFlagState ∧
      ownershipAfterFlagChange true true = .flagState ∧
      ownershipAfterFlagChange false false = .flagState := by decide

/-- 建造中的船舶：已登记的适用登记国法律，未登记的适用船舶建造地法律。
    第二百九十六条第三款（所有权）与第二百九十七条第三款（抵押权）共用同一规则。 -/
@[legal_model] def constructionVesselLaw (registered : Bool) : LegalSystem :=
  if registered then .registrationState else .constructionPlace

/-- 建造中船舶已登记适用登记国法、未登记适用建造地法。 -/
theorem construction_vessel_law_rule :
    constructionVesselLaw true = .registrationState ∧
      constructionVesselLaw false = .constructionPlace := by decide

/-! ### 第二百九十七条 船舶抵押权 -/

/-- 第二百九十七条第一款、第二款：船舶抵押权适用船旗国法律；船舶在光船租赁以前或者
    光船租赁期间设立船舶抵押权的，适用原船舶登记国法律。 -/
@[legal_model] def shipMortgageLaw (beforeOrDuringBareboatCharter : Bool) : LegalSystem :=
  if beforeOrDuringBareboatCharter then .originalRegistrationState else .flagState

/-- 普通抵押权适用船旗国法；光船租赁以前或者期间设立的抵押权适用原船舶登记国法。 -/
theorem ship_mortgage_rule :
    shipMortgageLaw false = .flagState ∧
      shipMortgageLaw true = .originalRegistrationState := by decide

/-- 建造中船舶的抵押权与所有权适用同一规则（登记国法 / 建造地法）。 -/
theorem under_construction_mortgage_uses_same_rule :
    constructionVesselLaw true = .registrationState ∧
      constructionVesselLaw false = .constructionPlace :=
  construction_vessel_law_rule

/-! ### 第二百九十八至三百条 优先权、留置权与受偿顺序 -/

/-- 第二百九十八条：船舶优先权，适用法院地法律。 -/
@[legal_model] def maritimeLienLaw : LegalSystem := .courtSeat

/-- 第二百九十九条：船舶留置权，适用船舶被留置地法律。 -/
@[legal_model] def possessoryLienLaw : LegalSystem := .lienPlace

/-- 第三百条：船舶优先权、船舶留置权和船舶抵押权相互之间的受偿顺序，适用法院地法律。 -/
@[legal_model] def lienPriorityLaw : LegalSystem := .courtSeat

/-- 优先权适用法院地法、留置权适用被留置地法、三者相互受偿顺序适用法院地法。 -/
theorem security_interest_conflict_rules :
    maritimeLienLaw = .courtSeat ∧
      possessoryLienLaw = .lienPlace ∧
      lienPriorityLaw = .courtSeat := ⟨rfl, rfl, rfl⟩

/-! ### 第三百零一条 船舶碰撞 -/

/-- 第三百零一条：船舶碰撞责任适用侵权行为地法律；碰撞发生在公海的适用法院地法律；
    同一国籍船舶之间发生碰撞的适用船旗国法律；碰撞发生后当事人协议选择适用法律的，
    按照其协议。协议优先适用；无协议时同一国籍优先于公海规则，公海规则优先于一般
    侵权行为地规则。 -/
@[legal_model] def collisionLaw (partyAgreement : Option LegalSystem) (sameNationality : Bool)
    (collisionOnHighSeas : Bool) : LegalSystem :=
  match partyAgreement with
  | some chosen => chosen
  | none =>
    if sameNationality then .flagState
    else if collisionOnHighSeas then .courtSeat
    else .tortPlace

/-- 碰撞责任的四条冲突规范：当事人协议、同一国籍（含公海）、公海、一般侵权行为地。 -/
theorem collision_law_rule :
    collisionLaw none false false = .tortPlace ∧
      collisionLaw none false true = .courtSeat ∧
      collisionLaw none true false = .flagState ∧
      collisionLaw none true true = .flagState ∧
      collisionLaw (some .courtSeat) false false = .courtSeat := by decide

/-- 当事人协议在任何情形下优先：协议选择的法律不受同一国籍、公海或者侵权行为地规则影响。 -/
theorem collision_agreement_always_wins (chosen : LegalSystem) (sameNationality highSeas : Bool) :
    collisionLaw (some chosen) sameNationality highSeas = chosen := by simp [collisionLaw]

/-! ### 第三百零二条 共同海损 -/

/-- 第三百零二条第一款：共同海损理算，适用理算地法律。 -/
@[legal_model] def generalAverageAdjustmentLaw : LegalSystem := .adjustmentPlace

/-- 第三百零二条第二款：当事人可以协议选择共同海损分摊请求适用的法律；
    当事人未选择的，适用航程终止地法律。 -/
@[legal_model] def generalAverageContributionLaw (partyAgreement : Option LegalSystem) :
    LegalSystem :=
  match partyAgreement with
  | some chosen => chosen
  | none => .voyageTerminus

/-- 共同海损：理算适用理算地法；分摊请求有协议按协议，无协议适用航程终止地法。 -/
theorem general_average_conflict_rules :
    generalAverageAdjustmentLaw = .adjustmentPlace ∧
      generalAverageContributionLaw none = .voyageTerminus ∧
      generalAverageContributionLaw (some .flagState) = .flagState := by decide

/-! ### 第三百零三、三百零四条 责任限制与油污损害 -/

/-- 第三百零三条：海事赔偿责任限制，适用法院地法律。 -/
@[legal_model] def liabilityLimitationLaw : LegalSystem := .courtSeat

/-- 第三百零四条：船舶油污损害责任，适用油污损害结果发生地法律。 -/
@[legal_model] def oilPollutionLaw : LegalSystem := .oilDamagePlace

/-- 海事赔偿责任限制适用法院地法；船舶油污损害责任适用油污损害结果发生地法。 -/
theorem limitation_and_oil_pollution_conflict_rules :
    liabilityLimitationLaw = .courtSeat ∧
      oilPollutionLaw = .oilDamagePlace := ⟨rfl, rfl⟩

/-! ### 第三百零五条 公共利益保留 -/

/-- 第三百零五条：依照本章规定适用外国法律，不得损害中华人民共和国的公共利益。 -/
@[legal_model] def foreignLawMayApply (harmsChinesePublicInterest : Bool) : Bool :=
  !harmsChinesePublicInterest

/-- 外国法律损害中华人民共和国公共利益的不得适用；不损害的可以适用。 -/
theorem foreign_law_public_interest_bar :
    foreignLawMayApply false = true ∧ foreignLawMayApply true = false := by decide

/-! ## 第十六章 附则（第三百零六至三百一十条） -/

/-! ### 第三百零六条 计算单位（复用 MaritimeCore） -/

/-- 第三百零六条第二句的三个换算基准日：法院判决之日、仲裁机构裁决之日、当事人协议之日。
    与 `MaritimeCore.ConversionDate` 同一枚举，不另建类型。 -/
@[legal_model] def sdrBaseDays : List MaritimeCore.ConversionDate :=
  [.judgmentDay, .awardDay, .agreementDay]

/-- 第三百零六条的复用：计算单位是特别提款权（`MaritimeCore.calc_unit_is_sdr`），
    换算基准日恰为三个，换算对计算单位数可加（`MaritimeCore.sdr_add`）。
    换算函数本体 `sdrToRmbFen` 在 `MaritimeCore`，不在此重复定义。 -/
theorem sdr_definition_reuses_core :
    MaritimeCore.calcUnitIsSdr = true ∧
      sdrBaseDays.length = 3 ∧
      (∀ (rate : MaritimeCore.SdrRate) (a b : Nat),
        MaritimeCore.sdrToRmbFen rate (a + b) =
          MaritimeCore.sdrToRmbFen rate a + MaritimeCore.sdrToRmbFen rate b) :=
  ⟨MaritimeCore.calc_unit_is_sdr, rfl, fun rate a b => MaritimeCore.sdr_add rate a b⟩

/-! ### 第三百零七条 条约优先与国际惯例 -/

/-- 第三百零七条第一款：中华人民共和国缔结或者参加的国际条约与本法有不同规定的，
    适用国际条约的规定；但是中华人民共和国声明保留的条款除外。 -/
@[legal_model] def treatyPrecedence (isParty : Bool) (treatyDiffers : Bool)
    (reserved : Bool) : Bool :=
  isParty && treatyDiffers && !reserved

/-- 条约优先成立当且仅当我国是条约当事方、条约与本法有不同规定且该条款未被声明保留。 -/
theorem treaty_precedence_rule :
    treatyPrecedence true true false = true ∧
      treatyPrecedence true true true = false ∧
      treatyPrecedence false true false = false ∧
      treatyPrecedence true false false = false := by decide

/-- 第三百零七条第二款：中华人民共和国法律和中华人民共和国缔结或者参加的国际条约
    没有规定的，可以适用国际惯例。适用国际惯例，不得损害中华人民共和国的公共利益。 -/
@[legal_model] def customMayApply (statuteAndTreatySilent : Bool)
    (harmsChinesePublicInterest : Bool) : Bool :=
  statuteAndTreatySilent && !harmsChinesePublicInterest

/-- 法律与条约均无规定且不损害公共利益时，国际惯例可以适用。 -/
theorem custom_law_rule :
    customMayApply true false = true ∧
      customMayApply true true = false ∧
      customMayApply false false = false := by decide

/-! ### 第三百零八条 国际合作与对等反制 -/

/-- 第三百零八条第一款：国家支持开展国际海运事务合作，推动海运业健康发展。 -/
@[legal_model] def stateSupportsInternationalMaritimeCooperation : Bool := true

/-- 第三百零八条第二款：任何国家或者地区在海上运输和船舶建造相关领域对中华人民共和国
    采取歧视性的禁止、限制或者其他类似措施的，中华人民共和国可以根据实际情况对
    有关国家或者地区采取相应的措施。 -/
@[legal_model] def reciprocalMeasuresPermitted (discriminatoryMeasure : Bool) : Bool :=
  discriminatoryMeasure

/-- 国家支持国际海运合作；存在歧视性措施时可以采取对等措施，不存在时该款不授权。 -/
theorem international_cooperation_and_reciprocity :
    stateSupportsInternationalMaritimeCooperation = true ∧
      reciprocalMeasuresPermitted true = true ∧
      reciprocalMeasuresPermitted false = false := by decide

/-! ### 第三百零九条 互保组织 -/

/-- 第三百零九条的可选会员类别：船舶所有人、船舶经营人、船舶管理人、船舶承租人。 -/
@[legal_auxiliary "第三百零九条会员类别的枚举，本身不作出法律判断"]
inductive MutualMember where
  /-- 船舶所有人。 -/
  | shipowner
  /-- 船舶经营人。 -/
  | operator
  /-- 船舶管理人。 -/
  | manager
  /-- 船舶承租人。 -/
  | charterer
  deriving DecidableEq, Repr

/-- 第三百零九条的组织承保范围：会员在船舶营运中发生的损失、产生的责任、支付的费用。 -/
@[legal_auxiliary "第三百零九条承保对象的枚举，本身不作出法律判断"]
inductive MutualCoverKind where
  /-- 会员在船舶营运中发生的损失。 -/
  | loss
  /-- 会员在船舶营运中产生的责任。 -/
  | liability
  /-- 会员在船舶营运中支付的费用。 -/
  | expense
  deriving DecidableEq, Repr

/-- 第三百零九条：四类主体均可作为会员自愿组成互保组织。 -/
@[legal_model] def mutualMembershipEligible (m : MutualMember) : Bool :=
  match m with
  | .shipowner => true
  | .operator => true
  | .manager => true
  | .charterer => true

/-- 第三百零九条：互保组织对会员在船舶营运中发生的损失、产生的责任或者支付的费用
    承担赔偿责任。 -/
@[legal_model] def mutualCoverKindCovered (k : MutualCoverKind) : Bool :=
  match k with
  | .loss => true
  | .liability => true
  | .expense => true

/-- 互保组织的会员类别与承保范围均覆盖条文所列各类。 -/
theorem mutual_protection_organization_rule :
    mutualMembershipEligible .shipowner = true ∧
      mutualMembershipEligible .operator = true ∧
      mutualMembershipEligible .manager = true ∧
      mutualMembershipEligible .charterer = true ∧
      mutualCoverKindCovered .loss = true ∧
      mutualCoverKindCovered .liability = true ∧
      mutualCoverKindCovered .expense = true := by decide

/-! ### 第三百一十条 施行日期 -/

/-- 施行日期的承载结构。 -/
@[legal_auxiliary "施行日期的承载结构，本身不作出法律判断"]
structure CommencementDate where
  /-- 年。 -/
  year : Nat
  /-- 月。 -/
  month : Nat
  /-- 日。 -/
  day : Nat
  deriving DecidableEq, Repr

/-- 第三百一十条：本法自 2026 年 5 月 1 日起施行。 -/
@[legal_model] def maritimeLawCommencement : CommencementDate := ⟨2026, 5, 1⟩

/-- 施行日期为 2026 年 5 月 1 日。 -/
theorem maritime_law_commencement :
    maritimeLawCommencement = ⟨2026, 5, 1⟩ ∧
      maritimeLawCommencement.year = 2026 := ⟨rfl, rfl⟩

/-! ## 法源与模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第一条的原文与版本定位，作为本模块主法源。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 1, "0"⟩
  quotation := "为了调整海上运输关系、船舶关系，保护当事人各方的合法权益，加强海洋生态环境保护，促进海上运输和经济贸易高质量发展，制定本法。"

/-- 第二条原文：海上运输的定义。 -/
@[legal_source] def statuteText2 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 2, "0"⟩
  quotation := "本法所称海上运输，是指海上货物运输和海上旅客运输，包括海江之间、江海之间的直达运输。"

/-- 第三条原文：船舶的定义与属具。 -/
@[legal_source] def statuteText3 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 3, "0"⟩
  quotation := "本法所称船舶，是指海船和其他海上移动式装置，但是用于军事的、政府公务的船舶和20总吨以下的小型船艇除外。船舶包括船舶属具。"

/-- 第四条原文：登记取得国籍、悬挂国旗与违法挂旗的责任。 -/
@[legal_source] def statuteText4 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 4, "0"⟩
  quotation := "船舶经依法登记取得中华人民共和国国籍，有权悬挂中华人民共和国国旗航行。\n船舶未依法悬挂中华人民共和国国旗或者违法悬挂其他国家、地区或者组织的旗帜航行的，由有关机关责令改正，并依法追究法律责任。"

/-- 第五条原文：港口之间的运输和拖航经营资格。 -/
@[legal_source] def statuteText5 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 5, "0"⟩
  quotation := "中华人民共和国港口之间的海上运输和拖航，由依法取得中华人民共和国国籍的船舶经营。但是，法律、行政法规另有规定的除外。\n非经国务院交通运输主管部门依法批准，外国籍船舶不得经营中华人民共和国港口之间的海上运输和拖航。"

/-- 第六条原文：监督管理主体。 -/
@[legal_source] def statuteText6 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 6, "0"⟩
  quotation := "国务院交通运输主管部门、有关地方人民政府及其交通运输主管部门依法对海上运输活动实施监督管理。"

/-- 第二百九十五条原文：合同的法律适用与境内港口的国际货物运输合同。 -/
@[legal_source] def statuteText295 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 295, "0"⟩
  quotation := "合同当事人可以选择合同适用的法律，但是法律另有规定的除外。合同当事人没有选择的，适用与合同有最密切联系的国家的法律。\n装货港或者卸货港位于中华人民共和国境内的国际海上货物运输合同，适用本法第四章的规定。"

/-- 第二百九十六条原文：船舶所有权的法律适用。 -/
@[legal_source] def statuteText296 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 296, "0"⟩
  quotation := "船舶所有权，适用船旗国法律。\n船旗发生变更的，变更后的船舶所有权，适用新船旗国法律，但是光船租赁引起的船旗变更除外。\n建造中的船舶所有权，船舶已经登记的，适用登记国法律；未经登记，适用船舶建造地法律。"

/-- 第二百九十七条原文：船舶抵押权的法律适用。 -/
@[legal_source] def statuteText297 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 297, "0"⟩
  quotation := "船舶抵押权，适用船旗国法律。\n船舶在光船租赁以前或者光船租赁期间，设立船舶抵押权的，适用原船舶登记国法律。\n建造中的船舶抵押权，船舶已经登记的，适用登记国法律；未经登记，适用船舶建造地法律。"

/-- 第二百九十八条原文：船舶优先权适用法院地法。 -/
@[legal_source] def statuteText298 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 298, "0"⟩
  quotation := "船舶优先权，适用法院地法律。"

/-- 第二百九十九条原文：船舶留置权适用被留置地法。 -/
@[legal_source] def statuteText299 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 299, "0"⟩
  quotation := "船舶留置权，适用船舶被留置地法律。"

/-- 第三百条原文：优先权、留置权与抵押权相互受偿顺序适用法院地法。 -/
@[legal_source] def statuteText300 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 300, "0"⟩
  quotation := "船舶优先权、船舶留置权和船舶抵押权相互之间的受偿顺序，适用法院地法律。"

/-- 第三百零一条原文：船舶碰撞责任的冲突规范与当事人协议。 -/
@[legal_source] def statuteText301 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 301, "0"⟩
  quotation := "船舶碰撞责任，适用侵权行为地法律。船舶碰撞发生在公海的，适用法院地法律。同一国籍船舶发生碰撞的，碰撞船舶之间的责任，适用船旗国法律。\n船舶碰撞发生后，当事人协议选择适用法律的，按照其协议。"

/-- 第三百零二条原文：共同海损理算与分摊请求的法律适用。 -/
@[legal_source] def statuteText302 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 302, "0"⟩
  quotation := "共同海损理算，适用理算地法律。\n当事人可以协议选择共同海损分摊请求适用的法律；当事人未选择的，适用航程终止地法律。"

/-- 第三百零三条原文：海事赔偿责任限制适用法院地法。 -/
@[legal_source] def statuteText303 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 303, "0"⟩
  quotation := "海事赔偿责任限制，适用法院地法律。"

/-- 第三百零四条原文：船舶油污损害责任适用损害结果发生地法。 -/
@[legal_source] def statuteText304 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 304, "0"⟩
  quotation := "船舶油污损害责任，适用油污损害结果发生地法律。"

/-- 第三百零五条原文：适用外国法律不得损害中国公共利益。 -/
@[legal_source] def statuteText305 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 305, "0"⟩
  quotation := "依照本章规定适用外国法律，不得损害中华人民共和国的公共利益。"

/-- 第三百零六条原文：计算单位的定义与换算基准日（换算本体在 MaritimeCore）。 -/
@[legal_source] def statuteText306 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 306, "0"⟩
  quotation := "本法所称计算单位，是指国际货币基金组织规定的特别提款权；其人民币数额为法院判决之日、仲裁机构裁决之日或者当事人协议之日，按照国际货币基金组织发布的特别提款权对人民币的汇率计算得出的人民币数额。"

/-- 第三百零七条原文：条约优先、声明保留除外与国际惯例的适用。 -/
@[legal_source] def statuteText307 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 307, "0"⟩
  quotation := "中华人民共和国缔结或者参加的国际条约与本法有不同规定的，适用国际条约的规定；但是，中华人民共和国声明保留的条款除外。\n中华人民共和国法律和中华人民共和国缔结或者参加的国际条约没有规定的，可以适用国际惯例。适用国际惯例，不得损害中华人民共和国的公共利益。"

/-- 第三百零八条原文：国际合作与对等反制措施。 -/
@[legal_source] def statuteText308 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 308, "0"⟩
  quotation := "国家支持开展国际海运事务合作，推动海运业健康发展。\n任何国家或者地区在海上运输和船舶建造相关领域对中华人民共和国采取歧视性的禁止、限制或者其他类似措施的，中华人民共和国可以根据实际情况对有关国家或者地区采取相应的措施。"

/-- 第三百零九条原文：互保组织的会员类别与承保对象。 -/
@[legal_source] def statuteText309 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 309, "0"⟩
  quotation := "船舶所有人、船舶经营人、船舶管理人或者船舶承租人等作为会员自愿组成互保组织，按照章程收取会费，对会员在船舶营运中发生的损失、产生的责任或者支付的费用承担赔偿责任。"

/-- 第三百一十条原文：施行日期。 -/
@[legal_source] def statuteText310 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 310, "0"⟩
  quotation := "本法自2026年5月1日起施行。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (chapterFourApplies, collisionLaw, constructionVesselLaw, contractDefaultLaw,
   coveredArticle, coveredArticleCount, customMayApply, flagBreach,
   foreignLawMayApply, generalAverageAdjustmentLaw, generalAverageContributionLaw,
   isSeaCarriage, isShip, legislativeAims, liabilityLimitationLaw, lienPriorityLaw,
   maritimeLawCommencement, maritimeLienLaw, mayFlyChineseFlag,
   mayOperateDomesticPortTrade, mutualCoverKindCovered, mutualMembershipEligible,
   oilPollutionLaw, ownershipAfterFlagChange, partyChoiceRespected, possessoryLienLaw,
   reciprocalMeasuresPermitted, sdrBaseDays, shipMortgageLaw,
   stateSupportsInternationalMaritimeCooperation, supervisoryAuthorities,
   treatyPrecedence)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。模型值是
    `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic, .purposive]
      conclusion := "本模块核验海商法总则、涉外关系的法律适用与附则（第一至六条、第二百九十五至三百一十条）：立法目的五项（1）；海上运输是海上货物运输与海上旅客运输并包括海江、江海之间直达运输（2）；船舶是海船和其他海上移动式装置，排除军事、政府公务船舶与20总吨以下（含20总吨）小型船艇，21总吨起才可能属于船舶，并包括属具（3）；登记取得中国国籍的船舶有权悬挂国旗，未依法悬挂或者违法悬挂他国旗帜的应当责令改正并依法追责（4）；国内港口间海上运输和拖航由中国籍船舶经营、法律行政法规另有规定除外，外国籍船舶须经国务院交通运输主管部门批准（5）；三类机关依法监督管理（6）；合同选择自由与最密切联系地兜底、境内港口的国际海上货物运输合同适用第四章（295）；所有权、抵押权、优先权、留置权及其顺位的冲突规范（296至300）；碰撞、共同海损、责任限制、油污损害的冲突规范与公共秩序保留（301至305）；计算单位与三个换算基准日复用 MaritimeCore（306）；条约优先与保留条款除外、国际惯例的补充适用及其公共利益限制（307）；国际合作与对等反制（308）；互保组织的会员与承保范围（309）；2026年5月1日施行（310）"
      scopeNote := "覆盖第一至六条、第二百九十五至三百一十条共 22 条。冲突规范以 LegalSystem 枚举与选择函数建模：合同（295）、所有权（296）、抵押权（297）、优先权（298）、留置权（299）、受偿顺序（300）、碰撞（301）、共同海损（302）、责任限制（303）、油污（304）。**解释口径**：第 3 条「20 总吨以下」按《民法典》第一千二百五十九条含本数，20 总吨本身属于小型船艇而排除，总吨位 > 20（21 总吨起）才可能构成船舶；小型船艇按总吨位口径给定，不另设独立事实参数。第 295 条「法律另有规定的除外」以 statuteSpecialRule 表示，除外后适用何种法律由该特别规定决定，本模块不预设；第 296 条光船租赁引起的船旗变更「除外」按仍适用原船旗国法处理；第 301 条同一国籍与公海两个连结点重叠时按特别规则优先（同一国籍船舶即使在公海碰撞也适用船旗国法）。**解释空白**：第十五章未规定外国法查明不能时的处理（替代适用法院地法与否）、未规定反致与转致，也未规定公共秩序保留之外的强制性规范；本模块不创设这些规则。**复用**：第 306 条的 SDR 换算函数、汇率结构与基准日枚举在 MaritimeCore，本模块只登记基准日清单并引用其可加性定理。**边界**：船舶 Ship 与 isShip 是本模块给出的基础类型；其余海商法业务模块以各自 Bool 事实承载船舶要件，本批次不改动它们。"
      supporting :=
        [⟨statuteText2, .relatedProvision, "第二条提供海上运输的范围与海江、江海之间直达运输的纳入"⟩,
         ⟨statuteText3, .relatedProvision, "第三条提供船舶的定义、三类除外情形与属具归属"⟩,
         ⟨statuteText4, .relatedProvision, "第四条提供船舶国籍登记、悬挂国旗权利与违法挂旗的后果"⟩,
         ⟨statuteText5, .relatedProvision, "第五条提供港口之间运输和拖航的经营资格与外国籍船舶批准要求"⟩,
         ⟨statuteText6, .relatedProvision, "第六条提供三类监督管理主体"⟩,
         ⟨statuteText295, .relatedProvision, "第二百九十五条提供合同选择自由、最密切联系地兜底与第四章强制适用"⟩,
         ⟨statuteText296, .relatedProvision, "第二百九十六条提供船舶所有权、船旗变更与建造中船舶的冲突规范"⟩,
         ⟨statuteText297, .relatedProvision, "第二百九十七条提供船舶抵押权、光船租赁与原船舶登记国的冲突规范"⟩,
         ⟨statuteText298, .relatedProvision, "第二百九十八条提供船舶优先权适用法院地法"⟩,
         ⟨statuteText299, .relatedProvision, "第二百九十九条提供船舶留置权适用被留置地法"⟩,
         ⟨statuteText300, .relatedProvision, "第三百条提供优先权、留置权、抵押权相互受偿顺序适用法院地法"⟩,
         ⟨statuteText301, .relatedProvision, "第三百零一条提供碰撞责任的侵权行为地、公海、同一国籍与当事人协议规则"⟩,
         ⟨statuteText302, .relatedProvision, "第三百零二条提供共同海损理算地与分摊请求的协议选择、航程终止地规则"⟩,
         ⟨statuteText303, .relatedProvision, "第三百零三条提供海事赔偿责任限制适用法院地法"⟩,
         ⟨statuteText304, .relatedProvision, "第三百零四条提供船舶油污损害责任适用损害结果发生地法"⟩,
         ⟨statuteText305, .relatedProvision, "第三百零五条提供公共秩序保留"⟩,
         ⟨statuteText306, .relatedProvision, "第三百零六条提供计算单位定义与三个换算基准日，换算本体复用 MaritimeCore"⟩,
         ⟨statuteText307, .relatedProvision, "第三百零七条提供条约优先、声明保留除外与国际惯例的补充适用"⟩,
         ⟨statuteText308, .relatedProvision, "第三百零八条提供国际合作与对等反制措施"⟩,
         ⟨statuteText309, .relatedProvision, "第三百零九条提供互保组织的会员类别与承保对象"⟩,
         ⟨statuteText310, .relatedProvision, "第三百一十条提供施行日期"⟩]
      assumptions := ["Ship 以 isSeaGoing、isOtherMobileMarineUnit、military、governmentService、grossTonnage、hasTackle 六项事实承载，20 总吨以下按 grossTonnage ≤ 20 排除（《民法典》第一千二百五十九条「以下包含本数」；20 总吨本身属于小型船艇而排除，21 总吨起才可能计入）；小型船艇按总吨位口径给定，不另设独立事实参数",
        "SeaCarriage 以 kind 与 route 两项承载，纯内河且无海上区段的运输不属本法所称海上运输",
        "FlagFacts 的 registeredInChina 表示经依法登记取得中国国籍；flagBreach 只在（中国籍且未依法悬挂中国国旗）或者违法悬挂他国旗帜时为真，外国籍船舶合法悬挂外国旗不落入该款",
        "CoastalTradeFacts 的 transportMinistryApproval 表示国务院交通运输主管部门依法批准；statuteException 表示法律、行政法规另有规定；运输与拖航同受第五条约束，不再区分",
        "LegalSystem 是连结点的抽象枚举，不表示任何具体国家的法律内容；冲突规范函数不判断准据法的实体规则",
        "第 301 条同一国籍与公海的竞合按特别规则优先，同一国籍船舶在公海碰撞适用船旗国法",
        "第 295 条当事人选择与未选择的兜底以 partyChoiceRespected 与 contractDefaultLaw 分别记录",
        "第 306 条的汇率水平、日期与 SDR 数额是外部事实，换算复用 MaritimeCore.sdrToRmbFen"]
      externalFacts := ["某船舶是否为海船或者其他海上移动式装置、是否用于军事或者政府公务、总吨位是否超过 20",
        "某船舶是否经依法登记取得中华人民共和国国籍、航行时实际悬挂何种旗帜、是否属于违法挂旗",
        "某运输是否属于海江之间、江海之间的直达运输或者纯内河运输",
        "某船舶是否经国务院交通运输主管部门依法批准经营国内港口间运输和拖航，是否存在法律、行政法规的除外规定",
        "合同当事人是否选择了准据法、装货港或者卸货港是否位于中国境内、是否属于国际海上货物运输合同",
        "船旗是否发生变更、是否由光船租赁引起，建造中船舶是否已经登记",
        "光船租赁以前或者期间是否设立船舶抵押权，船舶碰撞是否发生在公海、是否同一国籍、当事人是否协议选择法律",
        "共同海损理算地、当事人是否协议选择分摊请求准据法、航程终止地",
        "油污损害结果发生地，适用外国法律是否损害中华人民共和国公共利益",
        "我国是否为相关国际条约的缔约方、条约与本法是否有不同规定、是否声明保留条款，是否存在国际惯例",
        "是否存在歧视性措施，会员属于哪类主体、营运中发生的是损失、责任还是费用",
        "法院判决之日、仲裁机构裁决之日或者当事人协议之日及其 IMF 发布的 SDR 对人民币汇率"]
      }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeBasic

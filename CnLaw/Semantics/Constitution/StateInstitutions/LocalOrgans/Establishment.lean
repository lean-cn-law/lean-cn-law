import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 形式化范围：中华人民共和国宪法第95、96条（2018年文本）
- 第95条第一至三款：地方人大、政府与自治机关的设置、法定组织和工作及引述的基本原则。
- 第96条第一、二款：地方国家权力机关性质及县级以上地方人大常委会设置要求。
不代替组织法或具体机关事实认定。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans

open CnLaw.Organization

/-! ## 共用类型（非独立法律判断） -/

@[legal_model] inductive Unit where
  | province | municipality | county | city | municipalDistrict | township | ethnicTownship | town
  | autonomousRegion | autonomousPrefecture | autonomousCounty
  deriving DecidableEq, Repr

/-- 第95—96条所涉地方人大、政府和自治机关；类别不等于个案机关身份。 -/
@[legal_model] inductive Organ where | congress | government | autonomousOrgan | standingCommittee deriving DecidableEq

/-- 第96条第二款以县级为包含端点。输入须对应同一地方人大及其实际层级。 -/
@[legal_model] inductive Level where | belowCounty | county | aboveCounty deriving DecidableEq

/-- 第95条由法律规定的组织、工作事项，具体法律内容需要另查。 -/
@[legal_model] inductive Matter where | organization | work deriving DecidableEq

/-! ## 第95条第一至三款：地方机关设置与法定组织（第三款与前两款共用分类） -/


@[legal_model] def unitsInFirstParagraph : List Unit :=
  [.province,.municipality,.county,.city,.municipalDistrict,.township,.ethnicTownship,.town]

/-- 第95条第三款明确民族自治地方的自治机关适用范围。 -/
@[legal_model] def autonomousUnits : List Unit := [.autonomousRegion,.autonomousPrefecture,.autonomousCounty]

/-- 第95条逐款明列的设置要求。自治机关的具体组成另见第六节。 -/
@[legal_model] def requiredByArt95 (unit : Unit) (organ : Organ) :=
  match organ with
  | .congress | .government => unitsInFirstParagraph.contains unit
  | .autonomousOrgan => autonomousUnits.contains unit
  | .standingCommittee => false

/-- 第95条第二、三款转引法律的范围。自治机关还须遵循第三章第五、六节的基本原则。 -/
@[legal_model] def statutoryMatters : Organ → List Matter
  | .congress | .government => [.organization]
  | .autonomousOrgan => [.organization,.work]
  | .standingCommittee => []

/-- 第三章中自治机关组织和工作立法须遵循基本原则的两节。 -/
@[legal_model] def autonomousPrincipleSections : List Nat := [5,6]

/-- 将已审核的地方层级用语映射为类型；不从未知词语猜测所属层级。 -/
@[legal_model] def unitFromText : String → Option Unit
  | "省" => some .province
  | "直辖市" => some .municipality
  | "县" => some .county
  | "市" => some .city
  | "市辖区" => some .municipalDistrict
  | "乡" => some .township
  | "民族乡" => some .ethnicTownship
  | "镇" => some .town
  | "自治区" => some .autonomousRegion
  | "自治州" => some .autonomousPrefecture
  | "自治县" => some .autonomousCounty
  | _ => none

@[legal_source] def source2018Art95p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨95,0⟩,"1"⟩
  quotation := "省、直辖市、县、市、市辖区、乡、民族乡、镇设立人民代表大会和人民政府。"

@[legal_source] def source2018Art95p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨95,0⟩,"3"⟩
  quotation := "自治区、自治州、自治县设立自治机关。自治机关的组织和工作根据宪法第三章第五节、第六节规定的基本原则由法律规定。"

def localEstablishmentReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art95p1
  methods := [.literal,.systematic]
  conclusion := "第一款逐一确定设置人大和政府的单位；第三款另列自治机关。未列入本款不等于其他法源禁止设置。"
  scopeNote := "仅按两款明列单位及机关比较。"
  supporting := [⟨source2018Art95p3,.relatedProvision,"自治机关的三个明列单位。"⟩]
  externalFacts := ["机关所属行政单位及其类别。"]

@[legal_model] def localEstablishmentModelBinding :=
  CnLaw.LegalModel.mk localEstablishmentReading ((requiredByArt95, unitsInFirstParagraph, autonomousUnits, unitFromText))

@[legal_source] def source2018Art95p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨95,0⟩,"2"⟩
  quotation := "地方各级人民代表大会和地方各级人民政府的组织由法律规定。"

def localOrganizationReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art95p2
  methods := [.literal,.systematic]
  conclusion := "地方人大和政府的组织由法律规定；自治机关的组织和工作均由法律规定并遵循两节原则。"
  scopeNote := "仅区分本条明示的组织、工作及所引宪法章节，不代替具体组织法。"
  supporting := [⟨source2018Art95p3,.relatedProvision,"自治机关的工作及组织、第五六节引用。"⟩]

@[legal_model] def localOrganizationModelBinding :=
  CnLaw.LegalModel.mk localOrganizationReading ((statutoryMatters, autonomousPrincipleSections))

/-! ### 模型回归 -/

example : unitFromText "民族乡" = some .ethnicTownship := by decide
example : requiredByArt95 .county .congress = true := by decide
example : statutoryMatters .autonomousOrgan = [.organization,.work] := by decide

/-! ## 第96条第一款：地方国家权力机关 -/


@[legal_model] def organOfLocalStatePower : Organ := .congress

@[legal_source] def source2018Art96p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨96,0⟩,"1"⟩
  quotation := "地方各级人民代表大会是地方国家权力机关。"

def localStatePowerReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art96p1
  methods := [.literal]
  conclusion := "地方各级人民代表大会是地方国家权力机关。"
  scopeNote := "机关性质，不推出所有具体职权或其实际行使。"

@[legal_model] def localStatePowerModelBinding :=
  CnLaw.LegalModel.mk localStatePowerReading (organOfLocalStatePower)

/-! ### 模型回归 -/

example : organOfLocalStatePower = .congress := rfl

/-! ## 第96条第二款：县级以上地方人大常委会 -/


@[legal_model] def requiresStandingCommittee (organ : Organ) (level : Option Level) : FactStatus :=
  (FactStatus.ofBool (organ == .congress)).and
    ((level.map (fun l => FactStatus.ofBool (l != .belowCounty))).getD .undetermined)

/-- 2018年宪法第96条第二款原文。声明不依赖抽取层。 -/
@[legal_source] def standingCommitteeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001", "2018-03-11", ⟨96,0⟩, "2"⟩
  quotation := "县级以上的地方各级人民代表大会设立常务委员会。"

/-- 文义：以上含本数；本条只规定设置要求，不证明机关已实际设立。 -/
def standingCommitteeReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := standingCommitteeSource
  methods := [.literal]
  conclusion := "县级以上包含县级；地方人大属于该层级时适用设置常委会的要求。"
  scopeNote := "2018年宪法第96条第二款；地方人民代表大会，不扩及其他机关。"
  externalFacts := ["该具体机关是地方人大及其实际行政层级。"]

/-- 第96条第二款：由模型计算所覆盖的行政层级。 -/
@[legal_model] def standingCommitteeScope : CnLaw.LegalModel (List Level) :=
  ⟨standingCommitteeReading,
    [Level.belowCounty,.county,.aboveCounty].filter fun level =>
      requiresStandingCommittee .congress (some level) == .established⟩

/-! ### 模型回归 -/

example : requiresStandingCommittee .congress (some .county) = .established := by decide
example : requiresStandingCommittee .congress (some .belowCounty) = .negated := by decide
example : requiresStandingCommittee .congress none = .undetermined := by decide

end CnLaw.Semantics.Constitution.LocalOrgans

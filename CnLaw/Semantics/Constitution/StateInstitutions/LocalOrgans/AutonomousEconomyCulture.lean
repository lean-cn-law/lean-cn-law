import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousPowers

/-!
# 民族自治机关的财政、经济及文化事业（宪法第117—119条）

区分自治机关的管理权限与国家照顾自治地方利益的义务；财政收入归属、
国家计划、本地方事项及实际自治机关身份分别查证。文化遗产和文化发展的
职责与教育、科学、文化、卫生、体育事业的管理是不同事项。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.AutonomousEconomyCulture

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans

@[legal_model, legal_non_action] inductive Function where
  | fiscalManagement | localRevenueUse | localEconomicConstruction | considerLocalInterest
  | education | science | culture | health | sports | culturalHeritage | culturalDevelopment
  deriving DecidableEq, Repr

/-! ## 第117条第1款：财政管理自治权不等于确认具体收入归属。 -/

@[legal_versioned_model] def fiscalVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([.fiscalManagement] : List Function)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 117 "1"
      "民族自治地方的自治机关有管理地方财政的自治权。凡是依照国家财政体制属于民族自治地方的财政收入，都应当由民族自治地方的自治机关自主地安排使用。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "财政管理自治权不等于确认具体收入归属。"
                       scopeNote := "具体机关、事项归属与法定条件须核实，不由类型自动推出权限。" }) ()
  ] (projectionNames := ["","","","","","fiscalBinding"])

@[legal_model] def fiscalMapping : LegalModel.EnumerationMapping fiscalBinding :=
  ⟨[("管理地方财政的自治权",[.fiscalManagement])],by decide,by decide,by decide,by decide⟩

@[legal_model] def fiscalHistoricalMapping0 : LegalModel.EnumerationMapping fiscalVersions.case0 :=
  LegalModel.EnumerationMapping.rebind fiscalMapping rfl

@[legal_model] def fiscalHistoricalMapping1 : LegalModel.EnumerationMapping fiscalVersions.case1 :=
  LegalModel.EnumerationMapping.rebind fiscalMapping rfl

@[legal_model] def fiscalHistoricalMapping2 : LegalModel.EnumerationMapping fiscalVersions.case2 :=
  LegalModel.EnumerationMapping.rebind fiscalMapping rfl

@[legal_model] def fiscalHistoricalMapping3 : LegalModel.EnumerationMapping fiscalVersions.case3 :=
  LegalModel.EnumerationMapping.rebind fiscalMapping rfl

@[legal_model] def fiscalHistoricalMapping4 : LegalModel.EnumerationMapping fiscalVersions.case4 :=
  LegalModel.EnumerationMapping.rebind fiscalMapping rfl

@[norm_projection] def fiscalHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels fiscalVersions.rules

/-! ## 第117条第1款：依国家财政体制归属本地的财政收入应由自治机关自主安排使用。 -/

@[legal_versioned_model] def revenueVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([.localRevenueUse] : List Function)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 117 "1"
      "民族自治地方的自治机关有管理地方财政的自治权。凡是依照国家财政体制属于民族自治地方的财政收入，都应当由民族自治地方的自治机关自主地安排使用。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "依国家财政体制归属本地的财政收入应由自治机关自主安排使用。"
                       scopeNote := "具体机关、事项归属与法定条件须核实，不由类型自动推出权限。" }) ()
  ] (projectionNames := ["","","","","","revenueBinding"])

@[legal_model] def revenueMapping : LegalModel.EnumerationMapping revenueBinding :=
  ⟨[("自主地安排使用",[.localRevenueUse])],by decide,by decide,by decide,by decide⟩

@[legal_model] def revenueHistoricalMapping0 : LegalModel.EnumerationMapping revenueVersions.case0 :=
  LegalModel.EnumerationMapping.rebind revenueMapping rfl

@[legal_model] def revenueHistoricalMapping1 : LegalModel.EnumerationMapping revenueVersions.case1 :=
  LegalModel.EnumerationMapping.rebind revenueMapping rfl

@[legal_model] def revenueHistoricalMapping2 : LegalModel.EnumerationMapping revenueVersions.case2 :=
  LegalModel.EnumerationMapping.rebind revenueMapping rfl

@[legal_model] def revenueHistoricalMapping3 : LegalModel.EnumerationMapping revenueVersions.case3 :=
  LegalModel.EnumerationMapping.rebind revenueMapping rfl

@[legal_model] def revenueHistoricalMapping4 : LegalModel.EnumerationMapping revenueVersions.case4 :=
  LegalModel.EnumerationMapping.rebind revenueMapping rfl

@[norm_projection] def revenueHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels revenueVersions.rules

/-! ## 第118条第1款：国家计划指导下的地方性经济建设事业。 -/

@[legal_versioned_model] def economyVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([.localEconomicConstruction] : List Function)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 118 "1"
      "民族自治地方的自治机关在国家计划的指导下，自主地安排和管理地方性的经济建设事业。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "国家计划指导下的地方性经济建设事业。"
                       scopeNote := "具体机关、事项归属与法定条件须核实，不由类型自动推出权限。" }) ()
  ] (projectionNames := ["","","","","","economyBinding"])

@[legal_model] def economyMapping : LegalModel.EnumerationMapping economyBinding :=
  ⟨[("自主地安排和管理地方性的经济建设事业",[.localEconomicConstruction])],by decide,by decide,by decide,by decide⟩

@[legal_model] def economyHistoricalMapping0 : LegalModel.EnumerationMapping economyVersions.case0 :=
  LegalModel.EnumerationMapping.rebind economyMapping rfl

@[legal_model] def economyHistoricalMapping1 : LegalModel.EnumerationMapping economyVersions.case1 :=
  LegalModel.EnumerationMapping.rebind economyMapping rfl

@[legal_model] def economyHistoricalMapping2 : LegalModel.EnumerationMapping economyVersions.case2 :=
  LegalModel.EnumerationMapping.rebind economyMapping rfl

@[legal_model] def economyHistoricalMapping3 : LegalModel.EnumerationMapping economyVersions.case3 :=
  LegalModel.EnumerationMapping.rebind economyMapping rfl

@[legal_model] def economyHistoricalMapping4 : LegalModel.EnumerationMapping economyVersions.case4 :=
  LegalModel.EnumerationMapping.rebind economyMapping rfl

@[norm_projection] def economyHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels economyVersions.rules

/-! ## 第118条第2款：国家开发资源或建设企业时的利益照顾义务。 -/

@[legal_versioned_model] def interestVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([.considerLocalInterest] : List Function)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 118 "2"
      "国家在民族自治地方开发资源、建设企业的时候，应当照顾民族自治地方的利益。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "国家开发资源或建设企业时的利益照顾义务。"
                       scopeNote := "具体机关、事项归属与法定条件须核实，不由类型自动推出权限。" }) ()
  ] (projectionNames := ["","","","","","interestBinding"])

@[legal_model] def interestMapping : LegalModel.EnumerationMapping interestBinding :=
  ⟨[("照顾民族自治地方的利益",[.considerLocalInterest])],by decide,by decide,by decide,by decide⟩

@[legal_model] def interestHistoricalMapping0 : LegalModel.EnumerationMapping interestVersions.case0 :=
  LegalModel.EnumerationMapping.rebind interestMapping rfl

@[legal_model] def interestHistoricalMapping1 : LegalModel.EnumerationMapping interestVersions.case1 :=
  LegalModel.EnumerationMapping.rebind interestMapping rfl

@[legal_model] def interestHistoricalMapping2 : LegalModel.EnumerationMapping interestVersions.case2 :=
  LegalModel.EnumerationMapping.rebind interestMapping rfl

@[legal_model] def interestHistoricalMapping3 : LegalModel.EnumerationMapping interestVersions.case3 :=
  LegalModel.EnumerationMapping.rebind interestMapping rfl

@[legal_model] def interestHistoricalMapping4 : LegalModel.EnumerationMapping interestVersions.case4 :=
  LegalModel.EnumerationMapping.rebind interestMapping rfl

@[norm_projection] def interestHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels interestVersions.rules

/-! ## 第119条第1款：地方五类事业的管理、文化遗产保护整理和民族文化发展繁荣分别列明。 -/

@[legal_versioned_model] def cultureVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([.education,.science,.culture,.health,.sports,.culturalHeritage,.culturalDevelopment] : List Function)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 119 "1"
      "民族自治地方的自治机关自主地管理本地方的教育、科学、文化、卫生、体育事业，保护和整理民族的文化遗产，发展和繁荣民族文化。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "地方五类事业的管理、文化遗产保护整理和民族文化发展繁荣分别列明。"
                       scopeNote := "具体机关、事项归属与法定条件须核实，不由类型自动推出权限。" }) ()
  ] (projectionNames := ["","","","","","cultureBinding"])

@[legal_model] def cultureMapping : LegalModel.EnumerationMapping cultureBinding :=
  ⟨[("教育",[.education]),("科学",[.science]),("文化",[.culture]),("卫生",[.health]),("体育事业",[.sports]),("保护和整理民族的文化遗产",[.culturalHeritage]),("发展和繁荣民族文化",[.culturalDevelopment])],by decide,by decide,by decide,by decide⟩

@[legal_model] def cultureHistoricalMapping0 : LegalModel.EnumerationMapping cultureVersions.case0 :=
  LegalModel.EnumerationMapping.rebind cultureMapping rfl

@[legal_model] def cultureHistoricalMapping1 : LegalModel.EnumerationMapping cultureVersions.case1 :=
  LegalModel.EnumerationMapping.rebind cultureMapping rfl

@[legal_model] def cultureHistoricalMapping2 : LegalModel.EnumerationMapping cultureVersions.case2 :=
  LegalModel.EnumerationMapping.rebind cultureMapping rfl

@[legal_model] def cultureHistoricalMapping3 : LegalModel.EnumerationMapping cultureVersions.case3 :=
  LegalModel.EnumerationMapping.rebind cultureMapping rfl

@[legal_model] def cultureHistoricalMapping4 : LegalModel.EnumerationMapping cultureVersions.case4 :=
  LegalModel.EnumerationMapping.rebind cultureMapping rfl

@[norm_projection] def cultureHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels cultureVersions.rules

@[norm_projection] def fiscalProjection : LegalModel.EnumerationProjection fiscalBinding :=
  { relation := .authority, paragraphRelations := [.authority,.duty]
    actor := "民族自治地方的自治机关", prerequisites := []
    decode := fiscalMapping.decode }

@[norm_projection] def revenueProjection : LegalModel.EnumerationProjection revenueBinding :=
  { relation := .duty, paragraphRelations := [.authority,.duty]
    actor := "民族自治地方的自治机关"
    prerequisites := ["依照国家财政体制属于民族自治地方的财政收入"]
    decode := fun text => do
      let leading ← text.dropSuffix? "属于民族自治地方的财政收入"
      revenueMapping.decode leading.toString }

@[norm_projection] def economyProjection : LegalModel.EnumerationProjection economyBinding :=
  { relation := .authority, paragraphRelations := [.authority]
    actor := "民族自治地方的自治机关", prerequisites := ["在国家计划的指导下"]
    decode := economyMapping.decode }

@[norm_projection] def interestProjection : LegalModel.EnumerationProjection interestBinding :=
  { relation := .duty, paragraphRelations := [.duty]
    actor := "国家", prerequisites := ["在民族自治地方开发资源、建设企业的时候"]
    decode := interestMapping.decode }

@[norm_projection] def cultureProjection : LegalModel.EnumerationProjection cultureBinding :=
  { relation := .authority, paragraphRelations := [.authority]
    actor := "民族自治地方的自治机关", prerequisites := []
    decode := fun text => do
      let rest ← text.dropPrefix? "自主地管理本地方的"
      let [sectors,heritage,development] := rest.toString.splitOn "，" | none
      let a ← LegalModel.decodeCoveredClauses "、" cultureMapping.decode sectors
      let b ← cultureMapping.decode heritage
      let c ← cultureMapping.decode development
      return a ++ b ++ c
    variants := [(fun t => t.replace "科学、" "",some false),
                 (fun t => t.replace "教育、科学" "科学、教育",some true)]
    auditModelOmissions := true }

/-- 第119条主体复用第112条的自治机关角色，实际成员身份另查。 -/
@[legal_model] def cultureActor : LegalModel (List OrgType) :=
  ⟨cultureBinding.reading,[autonomousOrganRoleType]⟩

@[legal_model] def cultureActorMapping : LegalModel.EnumerationMapping cultureActor :=
  ⟨[("民族自治地方的自治机关",[autonomousOrganRoleType])],by decide,by decide,by decide,by decide⟩

@[legal_model, legal_organization_use] def cultureActorRefs :
    OrganizationReferences cultureActorMapping := ⟨fun kind => some (.organizationType kind)⟩

@[norm_projection] def cultureActorProjection : LegalModel.EnumerationProjection cultureActor :=
  { relation := .authority, paragraphRelations := [.authority]
    focus := .subject "自主地管理本地方的教育、科学、文化、卫生、体育事业，保护和整理民族的文化遗产，发展和繁荣民族文化"
    prerequisites := [],decode := cultureActorMapping.decode }

@[legal_model, legal_non_action] inductive CultureScope where
  | autonomousLocalManagement deriving DecidableEq, Repr

/-- 自主性及本地方范围不能因文化事项名称相同而丢失。 -/
@[legal_model] def cultureScope : LegalModel (List CultureScope) :=
  ⟨cultureBinding.reading,[.autonomousLocalManagement]⟩

@[legal_model] def cultureScopeMapping : LegalModel.EnumerationMapping cultureScope :=
  ⟨[("自主地管理本地方的",[.autonomousLocalManagement])],by decide,by decide,by decide,by decide⟩

@[norm_projection] def cultureScopeProjection : LegalModel.EnumerationProjection cultureScope :=
  { relation := .authority, paragraphRelations := [.authority],
    actor := "民族自治地方的自治机关",prerequisites := []
    decode := fun text => do
      let _ ← cultureProjection.decode text
      guard (text.startsWith "自主地管理本地方的")
      cultureScopeMapping.decode "自主地管理本地方的" }

/-- 归属是个案事实，不把管理财政权限当作全部财政收入归属本地。 -/
@[legal_model] def revenueUse (area : Unit) (actor : OrgType) (belongsLocally : FactStatus) : FactStatus :=
  if (autonomousOrganTypes area).contains actor then belongsLocally else .undetermined

@[legal_model] def revenueUseBinding : LegalModel (Unit → OrgType → FactStatus → FactStatus) :=
  ⟨revenueBinding.reading,revenueUse⟩

/-- 国家计划指导与地方性事业范围是相互独立的事实。 -/
@[legal_model] def economyAuthority (area : Unit) (actor : OrgType)
    (underNationalPlan localEnterprise : FactStatus) : FactStatus :=
  if (autonomousOrganTypes area).contains actor then FactStatus.and underNationalPlan localEnterprise
  else .undetermined

@[legal_model] def economyAuthorityBinding : LegalModel (Unit → OrgType → FactStatus → FactStatus → FactStatus) :=
  ⟨economyBinding.reading,economyAuthority⟩

/-- 国家是本款义务主体；开发资源或建设企业之一即可触发，不要求二者同时发生。
是否照顾利益，亦须另有证据。 -/
@[legal_model] def considerInterests (area : Unit) (stateActor developsResources buildsEnterprise
    interestsConsidered : FactStatus) : FactStatus :=
  if ethnicAutonomousAreas.contains area &&
      FactStatus.and stateActor (FactStatus.or developsResources buildsEnterprise) == .established
  then interestsConsidered else .undetermined

@[legal_model] def considerInterestsBinding :
    LegalModel (Unit → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨interestBinding.reading,considerInterests⟩

/-- 仅第119条明列事项，且限自治机关本地方职责；不能据同名文化概念取得跨地域权限。 -/
@[legal_model] def culturalFunctions (area : Unit) (actor : OrgType) (function : Function)
    (localScope : FactStatus) : FactStatus :=
  if (autonomousOrganTypes area).contains actor && cultureBinding.expected.contains function
  then localScope else .undetermined

@[legal_model] def culturalFunctionsBinding : LegalModel (Unit → OrgType → Function → FactStatus → FactStatus) :=
  ⟨cultureBinding.reading,culturalFunctions⟩

example : economyAuthority .autonomousCounty localGovernmentType .undetermined .established = .undetermined ∧
    considerInterests .autonomousCounty .established .negated .established .negated = .negated ∧
    culturalFunctions .autonomousCounty localGovernmentType .health .established = .established := by decide

end CnLaw.Semantics.Constitution.LocalOrgans.AutonomousEconomyCulture

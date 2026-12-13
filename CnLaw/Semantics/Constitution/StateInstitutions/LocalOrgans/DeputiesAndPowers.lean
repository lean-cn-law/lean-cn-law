import CnLaw.Kernel.LawSource.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment

/-! 宪法第97至99条：代表选举、届期、地方人大职权。第100条的不抵触条件另行建模。 -/
namespace CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers

/-! ## 已核对法源 -/

@[legal_source] def indirectElectionScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨97,0⟩,"1"⟩
  quotation := "省、直辖市、设区的市的人民代表大会代表由下一级的人民代表大会选举；"

@[legal_source] def directElectionScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨97,0⟩,"1"⟩
  quotation := "县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表由选民直接选举。"

@[legal_source] def electionMattersScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨97,0⟩,"2"⟩
  quotation := "地方各级人民代表大会代表名额和代表产生办法由法律规定。"

@[legal_source] def budgetScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨99,0⟩,"2"⟩
  quotation := "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告；"

@[legal_source] def source2018Art97p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨97,0⟩,"1"⟩
  quotation := "省、直辖市、设区的市的人民代表大会代表由下一级的人民代表大会选举；县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表由选民直接选举。"

@[legal_source] def source2018Art99p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨99,0⟩,"1"⟩
  quotation := "地方各级人民代表大会在本行政区域内，保证宪法、法律、行政法规的遵守和执行；依照法律规定的权限，通过和发布决议，审查和决定地方的经济建设、文化建设和公共事业建设的计划。"

@[legal_source] def source2018Art99p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨99,0⟩,"2"⟩
  quotation := "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告；有权改变或者撤销本级人民代表大会常务委员会不适当的决定。"

@[legal_source] def source2018Art99p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨99,0⟩,"3"⟩
  quotation := "民族乡的人民代表大会可以依照法律规定的权限采取适合民族特点的具体措施。"

open CnLaw CnLaw.Organization

/-! ## 法源声明 -/

/-- 1982年制定文本第98条。 -/
@[legal_source] def enactedTermSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","1982-12-04",⟨98,0⟩,"1"⟩
  quotation := "省、直辖市、设区的市的人民代表大会每届任期五年。县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会每届任期三年。"

/-- 1993年修正案第11条给出的第98条新文；不是独立公布的全文。 -/
@[legal_source] def amended1993TermSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","1993-03-29",⟨98,0⟩,"1"⟩
  quotation := "省、直辖市、县、市、市辖区的人民代表大会每届任期五年。乡、民族乡、镇的人民代表大会每届任期三年。"

/-- 2004年修正案第30条，另有该版正文。 -/
@[legal_source] def amended2004TermSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨98,0⟩,"1"⟩
  quotation := "地方各级人民代表大会每届任期五年。"

@[legal_source] def currentTermSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨98,0⟩,"1"⟩
  quotation := "地方各级人民代表大会每届任期五年。"

/-! ## 形式化模型 -/

inductive District where
  | province | municipality | dividedCity | county | undividedCity | municipalDistrict
  | township | ethnicTownship | town
  deriving DecidableEq

inductive Election where | direct | lowerCongress deriving DecidableEq

@[legal_model] def directDistricts : List District := [.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town]
@[legal_model] def indirectDistricts : List District := [.province,.municipality,.dividedCity]

@[legal_model] def electionMethod (d : District) : Election :=
  if directDistricts.contains d then .direct else .lowerCongress

inductive ElectionMatter where | allocation | method deriving DecidableEq
@[legal_model] def statutoryElectionMatters : List ElectionMatter := [.allocation,.method]

inductive Edition where | enacted1982 | amended1993 | amended2004 | amended2018 deriving DecidableEq

/-- 版本选择法源；相同条文的两个版本依然有各自的定位。 -/
def termSource : Edition → CnLaw.LawSource.SourceText
  | .enacted1982 => enactedTermSource
  | .amended1993 => amended1993TermSource
  | .amended2004 => amended2004TermSource
  | .amended2018 => currentTermSource

/-- 各版只改变五年届期的明列范围。不把选举方式当成届期的独立法律依据。 -/
def fiveYearDistricts : Edition → List District
  | .enacted1982 => [.province,.municipality,.dividedCity]
  | .amended1993 => [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict]
  | .amended2004 | .amended2018 => [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town]

/-- 共有届期计算，版本仅提供适用范围。 -/
@[legal_model] def termYears (e : Edition) (d : District) : Nat :=
  if (fiveYearDistricts e).contains d then 5 else 3

inductive Function where
  | ensureCompliance | publishResolution | passResolution | reviewLocalPlan | decideLocalPlan
  | reviewDevelopmentPlan | approveDevelopmentPlan | reviewBudget | approveBudget
  | reviewExecutionReport | approveExecutionReport | alterCommitteeDecision | revokeCommitteeDecision
  | ethnicMeasure
  deriving DecidableEq

/-- 各事实对应同一拟议行为。第99条的条件按各款分别规定；
不适当、同级、行政区域、依法权限以及适合民族特点均须外部核定。 -/
@[legal_model] def competence (f : Function) (level : Option Level) (district : Option District)
    (inRegion legalPower sameLevel inappropriate suitable : FactStatus) : FactStatus :=
  let countyPlus := requiresStandingCommittee .congress level
  match f with
  | .ensureCompliance => inRegion
  | .publishResolution | .passResolution | .reviewLocalPlan | .decideLocalPlan => legalPower
  | .reviewDevelopmentPlan | .approveDevelopmentPlan | .reviewBudget | .approveBudget
  | .reviewExecutionReport | .approveExecutionReport => countyPlus.and inRegion
  | .alterCommitteeDecision | .revokeCommitteeDecision => FactStatus.all [countyPlus,sameLevel,inappropriate]
  | .ethnicMeasure => FactStatus.all [
      (district.map (fun d => FactStatus.ofBool (d == .ethnicTownship))).getD .undetermined,
      legalPower,suitable]

/-! ## 原文及模型期望 -/
@[law_binding] def indirectElectionScope : CnLaw.LawSource.ScopeBinding District :=
  .ofSource indirectElectionScopeSource (indirectDistricts)

@[law_binding] def directElectionScope : CnLaw.LawSource.ScopeBinding District :=
  .ofSource directElectionScopeSource (directDistricts)

@[law_binding] def electionMattersScope : CnLaw.LawSource.ScopeBinding ElectionMatter :=
  .ofSource electionMattersScopeSource (statutoryElectionMatters)

/-- 历史版本无结构化 Norm 时，仍保留类型化模型及各版原文绑定。 -/
@[law_binding] def enactedTermBinding : CnLaw.LawSource.ValueBinding (District → Nat) :=
  .ofSource (termSource .enacted1982) (termYears .enacted1982)

@[law_binding] def amended1993TermBinding : CnLaw.LawSource.ValueBinding (District → Nat) :=
  .ofSource (termSource .amended1993) (termYears .amended1993)

@[law_binding] def amended2004TermBinding : CnLaw.LawSource.ValueBinding (District → Nat) :=
  .ofSource (termSource .amended2004) (termYears .amended2004)

/-- 2018年各类地方人大届期均以同一法定值核验。 -/
@[law_binding] def currentTermBinding : CnLaw.LawSource.ValueBinding Nat :=
  .ofSource (termSource .amended2018) (termYears .amended2018 .county)

/-- 第99条第二款的审查批准范围，地域条件由具体事实提供。 -/
@[law_binding] def budgetScope : CnLaw.LawSource.ScopeBinding Level :=
  .ofSource budgetScopeSource ([Level.belowCounty,.county,.aboveCounty].filter fun level =>
    competence .approveBudget (some level) none .established .undetermined .undetermined .undetermined .undetermined == .established)

/-! ## 模型回归 -/
example : termYears .enacted1982 .county = 3 := by decide
example : termYears .amended1993 .county = 5 := by decide
example : termYears .amended2004 .township = 5 := by decide
example : competence .revokeCommitteeDecision (some .county) none .undetermined .undetermined .established .undetermined .undetermined = .undetermined := by decide

/-! ## 法源与实质模型绑定 -/

@[law_binding] def electionMethodModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSource source2018Art97p1 (electionMethod)

@[law_binding] def localPowersModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSources source2018Art99p1 [source2018Art99p2, source2018Art99p3] (competence)

end CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers

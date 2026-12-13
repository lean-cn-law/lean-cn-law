import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment

/-!
# 形式化范围：中华人民共和国宪法第97—99条
- 第97条第一、二款：地方人大代表选举方式、法定名额及产生办法。
- 第98条：1982、1993、2004、2018版本的地方人大届期。
- 第99条第一至三款：地方人大职权及各款的地域、主体、依法等条件。
第100条的不抵触条件在 LocalLegislation 中另行建模；个案事实及有关授权须另核。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers

open CnLaw CnLaw.Organization

/-! ## 共用类型（非独立法律判断） -/

inductive District where
  | province | municipality | dividedCity | county | undividedCity | municipalDistrict
  | township | ethnicTownship | town
  deriving DecidableEq

inductive Election where | direct | lowerCongress deriving DecidableEq

inductive ElectionMatter where | allocation | method deriving DecidableEq

inductive Edition where | enacted1982 | amended1993 | amended2004 | amended2018 deriving DecidableEq

inductive Function where
  | ensureCompliance | publishResolution | passResolution | reviewLocalPlan | decideLocalPlan
  | reviewDevelopmentPlan | approveDevelopmentPlan | reviewBudget | approveBudget
  | reviewExecutionReport | approveExecutionReport | alterCommitteeDecision | revokeCommitteeDecision
  | ethnicMeasure
  deriving DecidableEq

/-! ## 第97条第一款：代表选举方式 -/

@[legal_source] def indirectElectionScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨97,0⟩,"1"⟩
  quotation := "省、直辖市、设区的市的人民代表大会代表由下一级的人民代表大会选举；"

@[legal_source] def directElectionScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨97,0⟩,"1"⟩
  quotation := "县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表由选民直接选举。"

@[legal_source] def source2018Art97p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨97,0⟩,"1"⟩
  quotation := "省、直辖市、设区的市的人民代表大会代表由下一级的人民代表大会选举；县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表由选民直接选举。"

def indirectElectionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := indirectElectionScopeSource
  methods := [.literal]
  status := .unverified
  conclusion := "省、直辖市和设区的市的人大代表由下一级人大选举。"
  scopeNote := "第97条第一款前段；不把间接选举泛化到未列举的单位。"

def directElectionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := directElectionScopeSource
  methods := [.literal]
  status := .unverified
  conclusion := "县、不设区的市、市辖区、乡、民族乡和镇的人大代表由选民直接选举。"
  scopeNote := "第97条第一款后段；实际选民资格另行核定。"

def electionMethodReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art97p1
  methods := [.literal]
  status := .unverified
  conclusion := "两段列举互相区分下一级人大选举与选民直接选举。"
  scopeNote := "按第97条第一款明列的九类行政单位；不推定未建模类别的规则。"
  externalFacts := ["具体人大所属行政单位。"]

@[legal_model] def directDistricts : List District := [.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town]

@[legal_model] def indirectDistricts : List District := [.province,.municipality,.dividedCity]

@[legal_model] def electionMethod (d : District) : Election :=
  if directDistricts.contains d then .direct else .lowerCongress

@[law_binding] def indirectElectionScope : CnLaw.LegalModel.ScopeBinding District :=
  .ofModel ⟨indirectElectionReading, indirectDistricts⟩

@[law_binding] def directElectionScope : CnLaw.LegalModel.ScopeBinding District :=
  .ofModel ⟨directElectionReading, directDistricts⟩

@[law_binding] def electionMethodModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofModel ⟨electionMethodReading, electionMethod⟩

/-! ### 模型回归 -/

example : electionMethod .dividedCity = .lowerCongress := by decide
example : electionMethod .undividedCity = .direct := by decide

/-! ## 第97条第二款：名额与产生办法 -/

@[legal_source] def electionMattersScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨97,0⟩,"2"⟩
  quotation := "地方各级人民代表大会代表名额和代表产生办法由法律规定。"

def electionMattersReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := electionMattersScopeSource
  methods := [.literal]
  status := .unverified
  conclusion := "地方人大代表名额、代表产生办法两项均由法律规定。"
  scopeNote := "仅规定法定事项，不直接推定名额或具体程序。"

@[legal_model] def statutoryElectionMatters : List ElectionMatter := [.allocation,.method]

@[law_binding] def electionMattersScope : CnLaw.LegalModel.ScopeBinding ElectionMatter :=
  .ofModel ⟨electionMattersReading, statutoryElectionMatters⟩

/-! ### 模型回归 -/

example : statutoryElectionMatters = [.allocation,.method] := by decide

/-! ## 第98条：各版届期（共用计算、不共用版别法源） -/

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

/-- 版本选择法源；相同条文的两个版本依然有各自的定位。 -/
def termSource : Edition → CnLaw.LawSource.SourceText
  | .enacted1982 => enactedTermSource
  | .amended1993 => amended1993TermSource
  | .amended2004 => amended2004TermSource
  | .amended2018 => currentTermSource

/-- 同一届期模型的版本化解释；即使2004、2018内容相同，也各自绑定独立原文。 -/
def termReading (e : Edition) : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
  { source := termSource e, methods := [.literal,.historical], status := .unverified
    conclusion := match e with
      | .enacted1982 => "省、直辖市、设区的市五年；其余明列地方人大三年。"
      | .amended1993 => "省、直辖市、县、市、市辖区五年；乡、民族乡、镇三年。"
      | .amended2004 | .amended2018 => "地方各级人民代表大会每届任期均为五年。"
    scopeNote := "各自宪法版本的通常届期，按届期条文选择范围，不以选举方式作为法律依据。"
    assumptions := ["1993年的市用现有两类市表示；2004和2018均在已建模的九类地方层级内核验。"]
    externalFacts := ["所适用的宪法版本和该人大实际行政层级。"] }

/-- 各版只改变五年届期的明列范围。不把选举方式当成届期的独立法律依据。 -/
@[legal_model] def fiveYearDistricts : Edition → List District
  | .enacted1982 => [.province,.municipality,.dividedCity]
  | .amended1993 => [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict]
  | .amended2004 | .amended2018 => [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town]

/-- 共有届期计算，版本仅提供适用范围。 -/
@[legal_model] def termYears (e : Edition) (d : District) : Nat :=
  if (fiveYearDistricts e).contains d then 5 else 3

/-- 历史版本无结构化 Norm 时，仍保留类型化模型及各版原文绑定。 -/
@[law_binding] def enactedTermBinding : CnLaw.LegalModel.ValueBinding (District → Nat) :=
  .ofModel ⟨termReading .enacted1982, termYears .enacted1982⟩

@[law_binding] def enactedTermScope : CnLaw.LegalModel.ScopeBinding District :=
  .ofModel ⟨termReading .enacted1982, fiveYearDistricts .enacted1982⟩

@[law_binding] def amended1993TermBinding : CnLaw.LegalModel.ValueBinding (District → Nat) :=
  .ofModel ⟨termReading .amended1993, termYears .amended1993⟩

@[law_binding] def amended1993TermScope : CnLaw.LegalModel.ScopeBinding District :=
  .ofModel ⟨termReading .amended1993, fiveYearDistricts .amended1993⟩

@[law_binding] def amended2004TermBinding : CnLaw.LegalModel.ValueBinding (District → Nat) :=
  .ofModel ⟨termReading .amended2004, termYears .amended2004⟩

@[law_binding] def amended2004TermScope : CnLaw.LegalModel.ScopeBinding District :=
  .ofModel ⟨termReading .amended2004, fiveYearDistricts .amended2004⟩

/-- 2018年各类地方人大届期均以同一法定值核验。 -/
@[law_binding] def currentTermBinding : CnLaw.LegalModel.ValueBinding Nat :=
  .ofModel ⟨termReading .amended2018, termYears .amended2018 .county⟩

@[law_binding] def currentTermScope : CnLaw.LegalModel.ScopeBinding District :=
  .ofModel ⟨termReading .amended2018, fiveYearDistricts .amended2018⟩

/-! ### 模型回归 -/

example : termYears .enacted1982 .county = 3 := by decide
example : termYears .amended1993 .county = 5 := by decide
example : termYears .amended2004 .township = 5 := by decide

/-! ## 第99条第一至三款：分别限定的地方人大职权（共用三态模型） -/

@[legal_source] def source2018Art99p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨99,0⟩,"1"⟩
  quotation := "地方各级人民代表大会在本行政区域内，保证宪法、法律、行政法规的遵守和执行；依照法律规定的权限，通过和发布决议，审查和决定地方的经济建设、文化建设和公共事业建设的计划。"

@[legal_source] def source2018Art99p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨99,0⟩,"2"⟩
  quotation := "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告；有权改变或者撤销本级人民代表大会常务委员会不适当的决定。"

@[legal_source] def budgetScopeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨99,0⟩,"2"⟩
  quotation := "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告；"

@[legal_source] def source2018Art99p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨99,0⟩,"3"⟩
  quotation := "民族乡的人民代表大会可以依照法律规定的权限采取适合民族特点的具体措施。"

def localPowersReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art99p1
  methods := [.literal,.systematic]
  status := .unverified
  conclusion := "三款分别限定本区域遵守执行、依法决定事项、县级以上审查批准及改变撤销本级常委会不适当决定、民族乡依法采取适合民族特点措施。"
  scopeNote := "第99条三个独立适用范围，不能把同级或地域限制任意扩张至别款。"
  supporting := [⟨source2018Art99p2,.relatedProvision,"审查批准与同级常委会决定的监督条件。"⟩,
    ⟨source2018Art99p3,.relatedProvision,"民族乡依法采取适合民族特点措施。"⟩]
  externalFacts := ["地域、层级、依法权限、决定是否同级及不适当、措施是否适合民族特点。"]

def budgetReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := budgetScopeSource
  methods := [.literal]
  status := .unverified
  conclusion := "县级以上含县级；审查批准预算、发展计划及执行情况报告限本行政区域。"
  scopeNote := "第99条第二款前段，仅所列审查批准事项。"
  externalFacts := ["地方人大实际层级及事项是否属于本行政区域。"]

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

@[law_binding] def localPowersModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofModel ⟨localPowersReading, competence⟩

/-- 第99条第二款的审查批准范围，地域条件由具体事实提供。 -/
@[law_binding] def budgetScope : CnLaw.LegalModel.ScopeBinding Level :=
  .ofModel ⟨budgetReading, [Level.belowCounty,.county,.aboveCounty].filter fun level =>
    competence .approveBudget (some level) none .established .undetermined .undetermined .undetermined .undetermined == .established⟩

/-! ### 模型回归 -/

example : competence .revokeCommitteeDecision (some .county) none .undetermined .undetermined .established .undetermined .undetermined = .undetermined := by decide
example : competence .passResolution (some .county) none .established .undetermined .undetermined .undetermined .undetermined = .undetermined := by decide
example : competence .approveBudget (some .county) none .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined := by decide

end CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers

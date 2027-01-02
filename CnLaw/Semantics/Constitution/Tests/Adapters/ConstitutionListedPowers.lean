-- @audit-support
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.ListedPowers
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»
import CnLaw.Kernel.Source.EnumerationProjection

/-! Independent typed review of the six actual listed authority items.
Only the finite expected inputs below are manually specified for testing.
The native governing item, actual authority and all action/object bindings
are obtained from the common selected source. -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers
open CnLaw CnLaw.Syntax.Static CnLawNormVerify CnLawNormVerify.ArticleAlignment
open CnLaw.Semantics.Constitution ListedPowers StateInstitution GeneralPrinciple
open CnLaw.Organization

private def inputs : List Author := registered_articles%

private def item10Pairs : List (Action × Subject) := [(.examine,.developmentPlan),(.approve,.developmentPlan),(.examine,.planExecutionReport),(.approve,.planExecutionReport)]
private def item11Pairs : List (Action × Subject) := [(.examine,.stateBudget),(.approve,.stateBudget),(.examine,.budgetExecutionReport),(.approve,.budgetExecutionReport)]
private def item12Pairs : List (Action × Subject) := [(.change,.standingCommitteeDecision),(.revoke,.standingCommitteeDecision)]
private def item13Pairs : List (Action × Subject) := [(.approve,.provinceEstablishment),(.approve,.autonomousRegionEstablishment),(.approve,.municipalityEstablishment)]
private def item14Pairs : List (Action × Subject) := [(.decide,.sarEstablishment),(.decide,.sarSystem)]
private def item15Pairs : List (Action × Subject) := [(.decide,.warAndPeace)]
/-- Independent finite expected values, not a source mapping. -/
def independentListedPairs : List (Action × Subject) :=
  [item10Pairs,item11Pairs,item12Pairs,item13Pairs,item14Pairs,item15Pairs].flatten

#guard ([item10Pairs,item11Pairs,item12Pairs,item13Pairs,item14Pairs,item15Pairs].map List.length) == [4,4,2,3,2,1]
#guard independentListedPairs.length == 16 && independentListedPairs.eraseDups.length == 16

def independentSubjects : List Subject :=
  [.developmentPlan,.planExecutionReport,.stateBudget,.budgetExecutionReport,.standingCommitteeDecision,
   .provinceEstablishment,.autonomousRegionEstablishment,.municipalityEstablishment,.sarEstablishment,.sarSystem,.warAndPeace]

private def projectItem (phrase : String) (expected : List (Action × Subject))
    {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    (item : Cursor s) (kind : NKind) : Option Norm := do
  let address ← item.node.row.grammar.address
  let list ← item.parent?
  let power ← (list.powerItem address).toOption
  let actor ← power.subject
  let pairs ← listedPairsForItem power
  let [openingMark,body,closingMark] ← item.children | none
  guard (power.item.id == item.id && power.modality.modality == some kind &&
    openingMark.node.row.grammar.category == .lex .PUNCT &&
    closingMark.node.row.grammar.category == .lex .PUNCT &&
    body.spelling == phrase && enumerationAgrees pairs expected)
  return {kind,who := actor.spelling,what := body.spelling,quote := item.spelling}

def listedItem10Review : CheckedSentence.Binding Edition :=
  ⟨article62, reviewed2018 inputs article62 `powers [`powers.modality] .power
    (projectItem "审查和批准国民经济和社会发展计划和计划执行情况的报告" item10Pairs)
    (.enumerationAt (.sentence "1" 1 [10]) (editionFamily.source .amended2018 62 "1.10" "（十）审查和批准国民经济和社会发展计划和计划执行情况的报告；") .power [(fun s => s.replace "国民经济和社会发展计划和计划执行情况的报告" "国家的预算和预算执行情况的报告")])⟩

def listedItem11Review : CheckedSentence.Binding Edition :=
  ⟨article62, reviewed2018 inputs article62 `powers [`powers.modality] .power
    (projectItem "审查和批准国家的预算和预算执行情况的报告" item11Pairs)
    (.enumerationAt (.sentence "1" 1 [11]) (editionFamily.source .amended2018 62 "1.11" "（十一）审查和批准国家的预算和预算执行情况的报告；") .power [])⟩

def listedItem12Review : CheckedSentence.Binding Edition :=
  ⟨article62, reviewed2018 inputs article62 `powers [`powers.modality] .power
    (projectItem "改变或者撤销全国人民代表大会常务委员会不适当的决定" item12Pairs)
    (.enumerationAt (.sentence "1" 1 [12]) (editionFamily.source .amended2018 62 "1.12" "（十二）改变或者撤销全国人民代表大会常务委员会不适当的决定；") .power [])⟩

def listedItem13Review : CheckedSentence.Binding Edition :=
  ⟨article62, reviewed2018 inputs article62 `powers [`powers.modality] .power
    (projectItem "批准省、自治区和直辖市的建置" item13Pairs)
    (.enumerationAt (.sentence "1" 1 [13]) (editionFamily.source .amended2018 62 "1.13" "（十三）批准省、自治区和直辖市的建置；") .power [])⟩

def listedItem14Review : CheckedSentence.Binding Edition :=
  ⟨article62, reviewed2018 inputs article62 `powers [`powers.modality] .power
    (projectItem "决定特别行政区的设立及其制度" item14Pairs)
    (.enumerationAt (.sentence "1" 1 [14]) (editionFamily.source .amended2018 62 "1.14" "（十四）决定特别行政区的设立及其制度；") .power [(fun s => s.replace "决定" "批准")])⟩

def listedItem15Review : CheckedSentence.Binding Edition :=
  ⟨article62, reviewed2018 inputs article62 `powers [`powers.modality] .power
    (projectItem "决定战争和和平的问题" item15Pairs)
    (.enumerationAt (.sentence "1" 1 [15]) (editionFamily.source .amended2018 62 "1.15" "（十五）决定战争和和平的问题；") .power [])⟩

#guard listedItem10Review.describe.isSome
#guard listedItem11Review.describe.isSome
#guard listedItem12Review.describe.isSome
#guard listedItem13Review.describe.isSome
#guard listedItem14Review.describe.isSome
#guard listedItem15Review.describe.isSome

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers

-- The open scope is a distinct legal obligation, not a closed item list.
namespace CnLaw.Semantics.Constitution.ListedPowers
open CnLaw.Organization

@[legal_auxiliary "Independently checked open-scope basis"]
private def residualIndependentBases : List ResidualPowerBasis := [.highestStatePowerOrganMatter]

@[legal_auxiliary "Project the open basis from the same selected authority"]
private def residualActualBases : List ResidualPowerBasis :=
  ((residualScope .amended2018).map Prod.snd).toList

@[legal_auxiliary "Verify the open scope independently of the closed enumeration"]
private theorem residualBasesMatch : residualIndependentBases = residualActualBases := by
  decide +kernel

/-- This test-only independent reference is checked against the native open
scope by residualBasesMatch. Its text decoder must not re-evaluate the entire
article to prove the same equality a second time. -/
@[legal_model] def residualPowerScope : CnLaw.LegalModel (List ResidualPowerBasis) :=
  ⟨residualPowerModelBinding.reading,residualIndependentBases⟩

@[legal_model] def residualPowerScopeMapping : CnLaw.LegalModel.EnumerationMapping residualPowerScope :=
  { entries := [("应当由最高国家权力机关行使的其他职权",[.highestStatePowerOrganMatter])] }

@[norm_projection] def residualPowerScopeProjection : CnLaw.LegalModel.EnumerationProjection residualPowerScope :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := []
    decode := residualPowerScopeMapping.decode }

end CnLaw.Semantics.Constitution.ListedPowers

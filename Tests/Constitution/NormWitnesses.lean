import CnLawNormVerify.Adapter
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.LocalLegislation
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.DeputiesAndPowers
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilAdministration
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteePersonnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeWork

/-! 宪法核验见证。下列三个缩写供单独编译使用，生成器逐项核对登记的模型来源。 -/
private abbrev provincialLegislationScopeSource := (CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation.provincialLegislationScope.reading.source)
private abbrev cityLegislationScopeSource := (CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation.cityLegislationScope.reading.source)
private abbrev legislationCityCompetence := (CnLaw.LegalModel.supportingSource CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation.ordinaryLocalLawBridgeModelBinding ⟨.registered "cn_02_035", "2023-03-13", ⟨81,0⟩, "1"⟩)

section
namespace CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers
open CnLaw CnLaw.Organization
/-! ## 原文术语映射 -/
private def districtFromText : String → Option District
  | "省" => some .province
  | "直辖市" => some .municipality
  | "设区的市" => some .dividedCity
  | "县" => some .county
  | "不设区的市" => some .undividedCity
  | "市辖区" => some .municipalDistrict
  | "乡" => some .township
  | "民族乡" => some .ethnicTownship
  | "镇" => some .town
  | _ => none

/-! ## Norm–Semantics 对照接口 -/
private def compareElection (r : Norm) : Option Bool := do
  guard (r.kind == .procedure && r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty && r.who.endsWith "的人民代表大会代表")
  let method ← match r.what with
    | "由下一级的人民代表大会选举" => some Election.lowerCongress
    | "由选民直接选举" => some .direct
    | _ => none
  let tokens := (r.who.dropEnd "的人民代表大会代表".length).toString.splitOn "、"
  let binding ← if r.quote == indirectElectionScope.quotation then some (indirectElectionScope, Election.lowerCongress)
    else if r.quote == directElectionScope.quotation then some (directElectionScope, Election.direct) else none
  let agrees ← CnLawNormVerify.compareEnumeration tokens districtFromText binding.1.expected
  return method == binding.2 && agrees

private def compareElectionMatters (r : Norm) : Option Bool := do
  guard (r.kind == .other && r.who == "地方各级人民代表大会代表" && r.cond.isEmpty &&
    r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let matters ← match r.what with
    | "代表名额和代表产生办法由法律规定" => some [ElectionMatter.allocation,.method]
    | "代表名额由法律规定" => some [.allocation]
    | _ => none
  guard (r.quote == electionMattersScope.quotation)
  return decide (matters.Perm electionMattersScope.expected)

private def termTemplate : Norm :=
  {kind := .other, who := "地方各级人民代表大会", what := "每届任期五年",
    when := "每届任期五年", amt := "五年", quote := "地方各级人民代表大会每届任期五年。"}

/-- 届期对照：独立核定的数量和法定期间表述。 -/
def currentTermBindingReview (model : CnLaw.LegalModel Nat)
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let binding := model
  let input := CnLawNormVerify.lookup binding.provision source
  let compare (r : Norm) : Option Bool := do
    let comparison ← CnLawNormVerify.compareReviewedValue binding
      [⟨termTemplate,5⟩,
       ⟨{termTemplate with what := "每届任期三年", when := "每届任期三年", amt := "三年"},3⟩]
      (.found [r])
    return comparison && (directDistricts ++ indirectDistricts).all fun d =>
      termYears (CnLaw.Edition.select .amended2018) d == binding.expected
  let edit (f : Norm → Norm) : Option Bool := do
    let rs ← input.decode some
    let r ← rs[0]?
    compare (f r)
  [edit id == some true,
   CnLawNormVerify.compareReviewedValue binding [⟨termTemplate,5⟩] input == some true,
   CnLawNormVerify.compareReviewedValue binding [⟨termTemplate,5⟩]
     (CnLawNormVerify.lookup binding.provision {source with items := []}) == none,
   edit (fun r => {r with what := "每届任期三年", when := "每届任期三年", amt := "三年"}) == some false,
   edit (fun r => {r with amt := ""}) == none,
   CnLawNormVerify.compareReviewedValue binding [⟨termTemplate,5⟩]
     (CnLawNormVerify.lookup binding.provision {source with edition := "missing-edition"}) == none,
   binding.readingCompleteness == some true,
   ({binding with reading := {binding.reading with methods := []}}).readingCompleteness == some false,
   CnLawNormVerify.compareReviewedValue binding [⟨termTemplate,5⟩]
     (CnLawNormVerify.lookup {binding.provision with edition := "2004-03-14"} source) == none,
   decide (currentTermScope.expected.Perm [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town])]

/-- 第99条第二款的审查批准权限。以各层级、地域输入核验范围。 -/
private def compareBudgetScope (r : Norm) : Option Bool := do
  guard (r.quote == budgetScope.quotation && r.kind == .power && r.what == "审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告" &&
    r.cond.isEmpty && r.exc.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let levels ← match r.who with
    | "县级以上的地方各级人民代表大会" => some [Level.county,.aboveCounty]
    | "地方各级人民代表大会" => some [.belowCounty,.county,.aboveCounty]
    | "高于县级的地方各级人民代表大会" => some [.aboveCounty]
    | _ => none
  let regional ← match r.scope with
    | "本行政区域内" => some true
    | "" => some false
    | _ => none
  return decide (levels.Perm budgetScope.expected) && [Level.belowCounty,.county,.aboveCounty].all fun l => [true,false].all fun inside =>
    [Function.reviewDevelopmentPlan,.approveDevelopmentPlan,.reviewBudget,.approveBudget,.reviewExecutionReport,.approveExecutionReport].all fun f =>
      competence f (some l) none (.ofBool inside) .undetermined .undetermined .undetermined .undetermined ==
        .ofBool (levels.contains l && (!regional || inside))

/-- 第99条第一款和第三款的限定，按实际被修饰的权限核验。 -/
private def compareConditionalPower (r : Norm) : Option Bool := do
  guard (r.exc.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let (functions, district, condition, fact) ←
    match r.kind,r.who,r.what with
    | .duty,"地方各级人民代表大会","保证宪法、法律、行政法规的遵守和执行" =>
      some ([Function.ensureCompliance],none,"在本行政区域内",true)
    | .power,"地方各级人民代表大会","通过和发布决议，审查和决定地方的经济建设、文化建设和公共事业建设的计划" =>
      some ([Function.passResolution,.publishResolution,.reviewLocalPlan,.decideLocalPlan],none,"依照法律规定的权限",false)
    | .permission,"民族乡的人民代表大会","采取适合民族特点的具体措施" =>
      some ([Function.ethnicMeasure],some District.ethnicTownship,"依照法律规定的权限",false)
    | _,_,_ => none
  guard (r.scope == (if fact then "本行政区域内" else "") && (r.cond == [condition] || r.cond.isEmpty))
  return [true,false].all fun b => functions.all fun f =>
    competence f (some .county) district (.ofBool b) (.ofBool b) .undetermined .undetermined .established ==
      .ofBool (r.cond.isEmpty || b)

/-- 本级与不适当两项事实须分别具备。 -/
private def compareCommitteeReview (r : Norm) : Option Bool := do
  guard (r.kind == .power && r.who == "县级以上的地方各级人民代表大会" &&
    r.cond.isEmpty && r.exc.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.scope.isEmpty && r.refs.isEmpty)
  let same ← match r.what with
    | "改变或者撤销本级人民代表大会常务委员会不适当的决定" => some true
    | "改变或者撤销人民代表大会常务委员会不适当的决定" => some false
    | _ => none
  return [true,false].all fun sameLevel => [true,false].all fun bad =>
    [Function.alterCommitteeDecision,.revokeCommitteeDecision].all fun f =>
      competence f (some .county) none .undetermined .undetermined (.ofBool sameLevel) (.ofBool bad) .undetermined ==
        .ofBool ((!same || sameLevel) && bad)

/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

def deputiesRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 amendment_1993 amendment_2004 : String) : List Bool :=
  let rows (a : Nat) (p : String) :=
    (lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some
  let check (a : Nat) (p : String) (i : Nat) (f : Norm → Option Bool) (edit : Norm → Norm) : Option Bool := do
    let rs ← rows a p
    let r ← rs[i]?
    f (edit r)
  let anchored (text sep term : String) := Id.run do
    let mut expected := []
    for (a,p,h) in [(97,"1","第九十七条"),(97,"2",""),(98,"1","第九十八条"),(99,"1","第九十九条"),(99,"2",""),(99,"3","")] do
      let some rs := rows a p | return false
      expected := expected ++ [(if h.isEmpty then "" else h ++ sep) ++ (if a == 98 then term else String.join (rs.map Norm.quote))]
    return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十七条")).take 6 == expected
  let original := "省、直辖市、设区的市的人民代表大会每届任期五年。县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会每届任期三年。"
  let middle := "省、直辖市、县、市、市辖区的人民代表大会每届任期五年。乡、民族乡、镇的人民代表大会每届任期三年。"
  let current := "地方各级人民代表大会每届任期五年。"
  [(rows 97 "1").map List.length == some 2,
   check 97 "1" 0 compareElection id == some true,
   check 97 "1" 1 compareElection id == some true,
   check 97 "1" 0 compareElection (fun r => {r with who := "设区的市、省、直辖市的人民代表大会代表"}) == some true,
   check 97 "1" 0 compareElection (fun r => {r with who := r.who.replace "设区的市" "不设区的市"}) == some false,
   check 97 "1" 0 compareElection (fun r => {r with what := "由选民直接选举"}) == some false,
   check 97 "1" 1 compareElection (fun r => {r with who := r.who.replace "民族乡、" ""}) == some false,
   check 97 "1" 1 compareElection (fun r => {r with who := "待核层级的人民代表大会代表"}) == none,
   check 97 "2" 0 compareElectionMatters id == some true,
   check 97 "2" 0 compareElectionMatters (fun r => {r with what := "代表名额由法律规定"}) == some false,
   (rows 99 "1").map List.length == some 2 && (rows 99 "2").map List.length == some 2,
   check 99 "1" 0 compareConditionalPower id == some true,
   check 99 "1" 1 compareConditionalPower id == some true,
   check 99 "1" 1 compareConditionalPower (fun r => {r with cond := []}) == some false,
   check 99 "2" 0 compareBudgetScope id == some true,
   check 99 "2" 0 compareBudgetScope (fun r => {r with who := "地方各级人民代表大会"}) == some false,
   check 99 "2" 0 compareBudgetScope (fun r => {r with who := "高于县级的地方各级人民代表大会"}) == some false,
   check 99 "2" 0 compareBudgetScope (fun r => {r with scope := ""}) == some false,
   check 99 "2" 1 compareCommitteeReview id == some true,
   check 99 "2" 1 compareCommitteeReview (fun r => {r with what := r.what.replace "本级" ""}) == some false,
   check 99 "3" 0 compareConditionalPower id == some true,
   check 99 "3" 0 compareConditionalPower (fun r => {r with cond := []}) == some false,
   anchored edition_1982 "　" enactedTermBinding.quotation,
   anchored edition_2004 " " amended2004TermBinding.quotation,
   anchored edition_2018 "　" currentTermBinding.quotation,
   enactedTermBinding.quotation == original,
   amended1993TermBinding.quotation == middle,
   amended2004TermBinding.quotation == current,
   currentTermBinding.quotation == current,
   enactedTermBinding.provision.edition == "1982-12-04",
   amended1993TermBinding.provision.edition == "1993-03-29",
   amended2004TermBinding.provision.edition == "2004-03-14",
   currentTermBinding.provision.edition == "2018-03-11",
   -- 逐行政层级核对正文所列届期，不调用选举方式或模型的五年范围作为预期。
   [District.province,.municipality,.dividedCity].all (fun d => enactedTermBinding.expected d == 5 && amended1993TermBinding.expected d == 5),
   [District.county,.undividedCity,.municipalDistrict].all (fun d => enactedTermBinding.expected d == 3 && amended1993TermBinding.expected d == 5),
   [District.township,.ethnicTownship,.town].all (fun d => enactedTermBinding.expected d == 3 && amended1993TermBinding.expected d == 3),
   [District.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town].all
     (fun d => amended2004TermBinding.expected d == 5 && termYears (CnLaw.Edition.select .amended2018) d == 5),
   decide (enactedTermScope.expected.Perm [.province,.municipality,.dividedCity]),
   decide (amended1993TermScope.expected.Perm [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict]),
   decide (amended2004TermScope.expected.Perm [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town]),
   enactedTermScope.provision.edition == "1982-12-04",
   amended1993TermScope.provision.edition == "1993-03-29",
   amended2004TermScope.provision.edition == "2004-03-14",
   enactedTermScope.readingCompleteness == some true && amended1993TermScope.readingCompleteness == some true &&
     amended2004TermScope.readingCompleteness == some true,
   lookup enactedTermBinding.provision constitution == .unavailableEdition,
   lookup amended1993TermBinding.provision constitution == .unavailableEdition,
   lookup amended2004TermBinding.provision constitution == .unavailableEdition,
   amendment_1993.contains (original ++ "\"修改为：\"" ++ middle),
   amendment_2004.contains (middle ++ "\"修改为：\"" ++ current),
   lookup ⟨.registered constitution.law,"2004-03-14",⟨98,0⟩,"1"⟩ constitution == .unavailableEdition]

end CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers
end

section
namespace CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation
open CnLaw CnLaw.Organization
open DeputiesAndPowers (Edition)
/-! ## 原文术语映射 -/
private def sourceFromText : String → Option HigherSource
  | "宪法" => some .constitution
  | "法律" => some .statute
  | "行政法规" => some .administrativeRegulation
  | "本省、自治区的地方性法规" => some .provincialRegulation
  | _ => none

/-! ## Norm–Semantics 对照接口 -/
private def compare (expected : Procedure) (r : Norm) : Option Bool := do
  guard (r.kind == .permission && r.exc.isEmpty && r.when.isEmpty && r.amt.isEmpty &&
    r.scope.isEmpty && r.refs.isEmpty)
  let (regions,bodies) ← match r.who with
    | "省、直辖市的人民代表大会和它们的常务委员会" => some ([Region.province,.municipality],[Body.congress,.standingCommittee])
    | "设区的市的人民代表大会和它们的常务委员会" => some ([Region.dividedCity],[Body.congress,.standingCommittee])
    | "设区的市的人民代表大会" => some ([Region.dividedCity],[Body.congress])
    | _ => none
  let procedure ← match r.what with
    | "制定地方性法规，报全国人民代表大会常务委员会备案" => some Procedure.fileWithNationalSC
    | "依照法律规定制定地方性法规，报本省、自治区人民代表大会常务委员会批准后施行" => some .provincialApprovalBeforeEffect
    | _ => none
  let sources ← match r.cond with
    | ["在不同宪法、法律、行政法规相抵触的前提下"] => ["宪法","法律","行政法规"].mapM sourceFromText
    | ["在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下"] =>
      ["宪法","法律","行政法规","本省、自治区的地方性法规"].mapM sourceFromText
    | ["在不同法律、宪法、行政法规和本省、自治区的地方性法规相抵触的前提下"] =>
      ["法律","宪法","行政法规","本省、自治区的地方性法规"].mapM sourceFromText
    | _ => none
  let binding := if expected == .fileWithNationalSC then provincialLegislationScope else cityLegislationScope
  guard (r.quote == binding.quotation)
  let expectedRegions := binding.expected
  return procedure == expected && decide (regions.Perm expectedRegions) && decide (bodies.Perm expressBodies) &&
    regions.all (fun a => decide (sources.Perm (superiorSources a)))

/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

def localLegislationRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 amendment_2018 : String) : List Bool :=
  let lookupRow (p : String) :=
    (lookup ⟨.registered constitution.law,constitution.edition,⟨100,0⟩,p⟩ constitution).decode some
  let trial (p : String) (expected : Procedure) (edit : Norm → Norm) : Option Bool := do
    let [r] ← lookupRow p | none
    let changed := edit r
    guard (changed.quote == r.quote)
    compare expected changed
  let firstQuote := (lookupRow "1").bind fun rs => (rs.head?).map Norm.quote
  let secondQuote := (lookupRow "2").bind fun rs => (rs.head?).map Norm.quote
  let lines (text : String) :=
    (text.splitOn "\n").dropWhile (!·.startsWith "第一百条")
  [trial "1" .fileWithNationalSC id == some true,
   trial "2" .provincialApprovalBeforeEffect id == some true,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with cond := ["在不同法律、宪法、行政法规和本省、自治区的地方性法规相抵触的前提下"]}) == some true,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with who := "设区的市的人民代表大会"}) == some false,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with cond := ["在不同宪法、法律、行政法规相抵触的前提下"]}) == some false,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with what := "制定地方性法规，报全国人民代表大会常务委员会备案"}) == some false,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with cond := []}) == none,
   (lookup cityLegislationScope.provision {constitution with items := []}).decode (fun rs => do
     let [r] := rs | none
     compare .provincialApprovalBeforeEffect r) == none,
   competence (CnLaw.Edition.select .amended2018) .dividedCity .congress (fun s => if s == .provincialRegulation then .negated else .established) .established == .negated,
   ((lines edition_1982).head?).map (fun s => (s.drop "第一百条　".length).toString) == firstQuote,
   ((lines edition_2004).head?).map (fun s => (s.drop "第一百条 ".length).toString) == firstQuote,
   ((lines edition_2018)[1]?) == secondQuote,
   secondQuote.any (fun q => amendment_2018.contains q),
   ((lines edition_2004)[1]?).any (·.startsWith "第一百零一条")]


/-- 真实两法证据，与已核定的布尔事实输入分离。仅核验命名的立法权限方面，不认定实际授权。 -/
def ordinaryLocalLawBridgeModelBindingReview
    (binding : CnLaw.LegalModel (Region → CnLaw.Semantics.Legislation.LocalLegislation.LocalFacts → Bool))
    (constitution legislation : CnLawNormVerify.Snapshot) : List Bool :=
  let find (source : CnLaw.LawSource.SourceText) (snapshot : CnLawNormVerify.Snapshot) : Option Norm := do
    let rs ← (lookup source.provision snapshot).decode some
    let [r] := rs.filter (fun r => r.quote == source.quotation) | none
    return r
  let combined (edit : Norm → Norm) (snapshot : CnLawNormVerify.Snapshot) : Option Bool := do
    let c ← find cityLegislationScopeSource constitution
    let p ← find provincialLegislationScopeSource constitution
    let l ← find legislationCityCompetence snapshot
    let l := edit l
    let first ← compare .fileWithNationalSC p
    let second ← compare .provincialApprovalBeforeEffect c
    guard (l.kind == .power && l.quote == legislationCityCompetence.quotation &&
      l.who == "设区的市的人民代表大会及其常务委员会" &&
      l.what == "对城乡建设与管理、生态文明建设、历史文化保护、基层治理等方面的事项制定地方性法规" &&
      l.cond == ["根据本市的具体情况和实际需要","在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下"] &&
      l.exc == ["法律对设区的市制定地方性法规的事项另有规定的，从其规定"])
    return first && second
  let facts : CnLaw.Semantics.Legislation.LocalLegislation.LocalFacts :=
    { actualLocalNeed := true, compatibleWithConstitutionLawAdmin := true,
      compatibleWithProvincialLegislation := true, cityMatter := true, specialStatute := none,
      startAuthorized := true, implementsNationalNormForLocalConditions := false,
      localAffairRequiringLegislation := true, art11Reserved := false,
      nationalLawOrAdminAlreadyMade := true }
  let supports (m : CnLaw.LegalModel (Region → CnLaw.Semantics.Legislation.LocalLegislation.LocalFacts → Bool)) :=
    m.supporting.length == 8 && m.supporting.all (fun source => (find source
      (if source.provision.law == .registered constitution.law then constitution else legislation)).isSome)
  [binding.readingCompleteness == some true,
   !supports {binding with reading := {binding.reading with supporting := []}},
   binding.supporting.length == 8,
   supports binding,
   combined id legislation == some true,
   combined (fun r => {r with exc := []}) legislation == none,
   combined (fun r => {r with cond := r.cond.take 1}) legislation == none,
   combined id {legislation with items := []} == none,
   combined id {legislation with edition := "wrong-edition"} == none,
   binding.expected .dividedCity facts,
   !(binding.expected .dividedCity {facts with startAuthorized := false}),
   !(binding.expected .dividedCity {facts with specialStatute := some false}),
   !(binding.expected .dividedCity {facts with art11Reserved := true}),
   !(binding.expected .dividedCity {facts with compatibleWithProvincialLegislation := false}),
   -- 已确定机关及全部兼容条件，并不能填补未知的依法权限。
   (combined id legislation == some true &&
    competence (CnLaw.Edition.select .amended2018) .dividedCity .congress (fun _ => .established) .undetermined == .undetermined),
   competence (CnLaw.Edition.select .amended2018) .dividedCity .congress (fun _ => .established) .negated == .negated,
   competence (CnLaw.Edition.select .amended2018) .dividedCity .congress (fun _ => .established) .established == .established]

end CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation
end

section
namespace CnLaw.Semantics.Constitution.CouncilAdministration
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.CouncilAdministration
open NormSemanticsPilot (lookup)


def councilAdministrationNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 edition_1982 amendment_2004 : String) : List Bool :=
  let lines89 (text : String) :=
    (((text.splitOn "\n").dropWhile (!·.startsWith "第八十九条")).drop 13).take 5
  let current := lines89 edition_2018
  let old := "（十六）决定省、自治区、直辖市的范围内部分地区的戒严"
  let modern := "（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态"
  let row (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let quote ← current[i]?
    let rs ← (lookup ⟨.registered constitution.law,constitution.edition,⟨89,0⟩,"1"⟩ constitution).decode some
    let [base] := rs.filter (·.quote == quote) | none
    let r := edit base
    guard (r == {base with what := r.what, cond := r.cond} && r.kind == .power && r.who == "国务院")
    return r
  let oversight (localOrg : Bool) (edit : Norm → Norm) : Option Bool := do
    let r ← row (if localOrg then 1 else 0) edit
    guard r.cond.isEmpty
    let prefixText := if localOrg then "改变或者撤销地方各级国家行政机关的不适当的" else "改变或者撤销各部、各委员会发布的不适当的"
    guard (r.what.startsWith prefixText)
    let docs ← match (r.what.drop prefixText.length).toString with
      | "命令、指示和规章" => some [Instrument.order,.instruction,.rule]
      | "决定和命令" | "命令和决定" => some [.decision,.order]
      | _ => none
    let issuers := if localOrg then [Issuer.localAdministrativeOrgan] else [.ministry,.commission]
    return issuers.all fun issuer => [ReviewAction.alter,.revoke].all fun a =>
      [Instrument.order,.instruction,.rule,.decision].all fun doc =>
        review stateCouncilOrgId a issuer doc .established == .ofBool (docs.contains doc)
  let division (edit : Norm → Norm) : Option Bool := do
    let r ← row 2 edit
    guard (r.cond.isEmpty && r.quote == provincialDivisionBinding.quotation)
    let [upper,lower] := r.what.splitOn "，" | none
    guard (lower == "批准自治州、县、自治县、市的建置和区域划分")
    let establish ← if upper == "批准省、自治区、直辖市的区域划分" then some false else
      if upper == "批准省、自治区、直辖市的建置和区域划分" then some true else none
    return decide (provincialDivisionBinding.expected.1.Perm [Division.province,.municipality,.autonomousRegion,.autonomousPrefecture,.county,.autonomousCounty,.city]) &&
      [Division.province,.autonomousRegion,.municipality].all (fun u =>
      approves stateCouncilOrgId .establishment u == establish && approves stateCouncilOrgId .territorialDivision u) &&
      [Division.autonomousPrefecture,.county,.autonomousCounty,.city].all (fun u =>
        approves stateCouncilOrgId .establishment u && approves stateCouncilOrgId .territorialDivision u)
  let emergencyArea (edit : Norm → Norm) : Option Bool := do
    let r ← row 3 edit
    guard (r.cond == ["依照法律规定"])
    let area ← match r.what with
      | "依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态" => some CommitteeDecisions.Area.subprovincial
      | "依照法律规定决定全国进入紧急状态" => some .nationwide
      | _ => none
    return emergency stateCouncilOrgId (some area) .established == .established &&
      CommitteeDecisions.authority npcscOrgId (.emergency area) .undetermined .undetermined .undetermined == .negated
  let personnelScope (edit : Norm → Norm) : Option Bool := do
    let r ← row 4 edit
    guard (r.cond.isEmpty || r.cond == ["依照法律规定"])
    let [staff,people] := r.what.splitOn "，" | none
    guard (staff == "审定行政机构的编制")
    let qualified ← match people with
      | "依照法律规定任免、培训、考核和奖惩行政人员" => some true
      | "无需法律依据即可任免、培训、考核和奖惩行政人员" => some false
      | _ => none
    guard (r.cond == (if qualified then ["依照法律规定"] else []))
    return approvesStaffing stateCouncilOrgId .established == .established &&
      [PersonnelAction.appoint,.remove,.train,.assess,.reward,.discipline].all fun a =>
        personnel stateCouncilOrgId a .established (fun _ => .undetermined) ==
          (if qualified then .undetermined else .established)
  [current[3]? == some (modern ++ "；"),
   lines89 edition_2004 == current,
   lines89 edition_1982 == current.set 3 (old ++ "；"),
   amendment_2004.contains ("第十六项\"" ++ old ++ "\"修改为\"" ++ modern ++ "\""),
   namedRegime (CnLaw.Edition.select .enacted1982) == .martialLaw && namedRegime (CnLaw.Edition.select .amended2004) == .emergency,
   oversight false id == some true && oversight true id == some true,
   oversight true (fun r => {r with what := r.what.replace "决定和命令" "命令和决定"}) == some true,
   oversight false (fun r => {r with what := r.what.replace "命令、指示和规章" "决定和命令"}) == some false,
   review stateCouncilOrgId .revoke .commission .rule .undetermined == .undetermined,
   division id == some true,
   division (fun r => {r with what := r.what.replace "直辖市的区域" "直辖市的建置和区域"}) == some false,
   emergencyArea id == some true,
   emergencyArea (fun r => {r with what := "依照法律规定决定全国进入紧急状态"}) == some false,
   emergencyArea (fun r => {r with cond := []}) == none,
   emergency stateCouncilOrgId (some .subprovincial) .undetermined == .undetermined,
   emergency stateCouncilOrgId none .established == .undetermined,
   emergency stateCouncilOrgId (some .individualProvince) .established == .negated,
   CommitteeDecisions.authority npcscOrgId (.emergency .individualProvince) .undetermined .undetermined .undetermined == .established,
   personnelScope id == some true,
   personnelScope (fun r => {r with what := r.what.replace "依照法律规定" ""}) == none,
   personnelScope (fun r => {r with what := r.what.replace "依照法律规定" "无需法律依据即可", cond := []}) == some false,
   personnelScope (fun r => {r with cond := []}) == none,
   personnel stateCouncilOrgId .assess .established (fun a => if a == .train then .established else .undetermined) == .undetermined]

/-- 同一法源的列举与批准行为联合核验。 -/
def provincialDivisionBindingReview
    (model : CnLaw.LegalModel (List Division × (CnLaw.Organization.OrgId → Approval → Division → Bool)))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let decode : String → Option Division
    | "省" => some .province | "自治区" => some .autonomousRegion | "直辖市" => some .municipality
    | "自治州" => some .autonomousPrefecture | "县" => some .county | "自治县" => some .autonomousCounty
    | "市" => some .city | _ => none
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let rs ← (lookup model.provision data).decode some
    let [n] := rs.filter (·.quote == model.quotation) | none
    let r := edit n
    guard (r == {n with what := r.what, who := r.who} && r.kind == .power && r.cond.isEmpty)
    let actor ← if r.who == "国务院" then some stateCouncilOrgId
      else if r.who == "全国人民代表大会" then some npcOrgId else none
    let [upper,lower] := r.what.splitOn "，" | none
    let parse (clause : String) : Option (List Division × Bool) := do
      guard (clause.startsWith "批准")
      let suffix ← if clause.endsWith "的建置和区域划分" then some ("的建置和区域划分",true)
        else if clause.endsWith "的区域划分" then some ("的区域划分",false) else none
      let names := ((clause.drop 2 |>.dropEnd suffix.1.length).toString).splitOn "、"
      return (← names.mapM decode, suffix.2)
    let (a,ae) ← parse upper
    let (b,be) ← parse lower
    let units := [Division.province,.autonomousRegion,.municipality,.autonomousPrefecture,.county,.autonomousCounty,.city]
    return decide ((a ++ b).Perm model.expected.1) && [stateCouncilOrgId,npcOrgId].all fun who =>
      units.all fun d => [Approval.territorialDivision,.establishment].all fun action =>
        model.expected.2 who action d == (who == actor &&
          ((a.contains d && (action == .territorialDivision || ae)) ||
           (b.contains d && (action == .territorialDivision || be))))
  let check := compare snapshot
  [check id == some true,
   check (fun r => {r with what := r.what.replace "省、自治区、直辖市" "直辖市、省、自治区"}) == some true,
   check (fun r => {r with what := r.what.replace "自治州、县、自治县、市" "自治州、县、市"}) == some false,
   check (fun r => {r with what := r.what.replace "自治州、县、自治县、市" "自治州、县、县、市"}) == some false,
   check (fun r => {r with what := r.what.replace "省、自治区、直辖市的区域划分" "省、自治区、直辖市的建置和区域划分"}) == some false,
   check (fun r => {r with who := "全国人民代表大会"}) == some false,
   check (fun r => {r with what := ""}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none]

end CnLaw.Semantics.Constitution.CouncilAdministration
end

section
namespace CnLaw.Semantics.Constitution.Presidency
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Presidency
open NormSemanticsPilot (lookup)
-- 同一届数下，由正文独立给出预期；注入沿用旧限额的模型应在新版失配。

def presidencyNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 amendment_2018 : String) : List Bool :=
  let src (edition : String) (a : Nat) (p : String) :=
    lookup ⟨.registered constitution.law,edition,⟨a,0⟩,p⟩ constitution
  let row (a : Nat) (p : String) (edit : Norm → Norm) : Option Norm := do
    let [n] ← (src constitution.edition a p).decode some | none
    let r := edit n
    guard (r.quote == n.quote && r.scope.isEmpty && r.exc.isEmpty && (a == 83 || r.when.isEmpty) && r.refs.isEmpty)
    return r
  let term := "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同"
  let previous := term ++ "，连续任职不得超过两届。"
  let termLine (text : String) :=
    (((text.splitOn "\n").dropWhile (!·.startsWith "第七十九条"))[2]?)
  let termAmendment (evaluate : Edition → Nat → Option Bool) (edition : Edition)
      (text : String) (terms : Nat) : Option Bool := do
    let clause ← termLine text
    let expected : Option Bool ← if clause == previous then some (some (decide (terms ≤ 2)))
      else if clause == term ++ "。" then some none else none
    return evaluate edition terms == expected
  let eligibility (edit : Norm → Norm) : Option Bool := do
    let r ← row 79 "2" edit
    guard (r.quote == eligibilityBinding.quotation && r.kind == .permission && r.who == "有选举权和被选举权的年满四十五周岁的中华人民共和国公民" &&
      r.what == "可以被选为中华人民共和国主席、副主席" && r.amt == "年满四十五周岁")
    let conditions := ["有选举权和被选举权","年满四十五周岁","中华人民共和国公民"]
    let alternatives ← if decide (r.cond.Perm conditions) then some false
      else if decide (r.cond.Perm ["有选举权或者被选举权","年满四十五周岁","中华人民共和国公民"]) then some true else none
    return [true,false].all fun citizen => [true,false].all fun vote => [true,false].all fun stand =>
      [44,45,46].all fun age => eligibilityBinding.expected.holds age == (age ≥ 45) && candidate (.ofBool citizen) (.ofBool vote) (.ofBool stand) (some age) ==
        .ofBool (citizen && (if alternatives then vote || stand else vote && stand) && age ≥ 45)
  let actText := "公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，宣布进入紧急状态，宣布战争状态，发布动员令"
  let basis := "根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定"
  let promulgation (edit : Norm → Norm) : Option Bool := do
    let r ← row 80 "1" edit
    guard (r.kind == .power && r.who == "中华人民共和国主席" && r.what == actText && r.amt.isEmpty)
    let independent ← if r.cond == [basis] then some false else if r.cond == ["主席自行决定"] then some true else none
    return [npcOrgId,npcscOrgId].all fun org => [false,true].all fun evidence =>
      exercise .president .promulgate org (fun _ _ => .ofBool evidence) == .ofBool (independent || evidence)
  let historical (text sep third : String) := Id.run do
    let ls := ((text.splitOn "\n").dropWhile (!·.startsWith "第七十九条")).take 4
    return ls == ["第七十九条" ++ sep ++ "中华人民共和国主席、副主席由全国人民代表大会选举。",
      "有选举权和被选举权的年满四十五周岁的中华人民共和国公民可以被选为中华人民共和国主席、副主席。",
      third, "第八十条" ++ sep ++ "中华人民共和国主席" ++ basis ++ "，" ++ actText ++ "。"]
  let institutional : Option Bool := do
    let e ← row 79 "1" id
    let t ← row 79 "3" id
    guard (e.kind == .procedure && e.what == "选举中华人民共和国主席、副主席" && e.cond.isEmpty &&
      t.kind == .other && t.who == "中华人民共和国主席、副主席" && t.cond.isEmpty &&
      t.what == "每届任期同全国人民代表大会每届任期相同" && t.quote == termCeilingBinding.quotation && termCeilingBinding.expected == none)
    return e.who == "全国人民代表大会" && [Personnel.Office.president,.vicePresident].all fun o =>
      (Personnel.selection o).actor == npcOrgId && (Personnel.selection o).action == .elect
  let continuingText (text sep : String) := Id.run do
    let paths := [(81,"1","第八十一条"),(82,"1","第八十二条"),(82,"2",""),(83,"1","第八十三条"),
      (84,"1","第八十四条"),(84,"2",""),(84,"3","")]
    let ls := ((text.splitOn "\n").dropWhile (!·.startsWith "第八十一条")).take paths.length
    return ls.length == paths.length && (ls.zip paths).all fun (line,(a,p,h)) =>
      ((src constitution.edition a p).decode fun rs =>
        if a == 84 && p == "3" then (rs.head?).map Norm.quote else some (String.join (rs.map Norm.quote))).any fun q =>
        line == (if h.isEmpty then "" else h ++ sep) ++ q
  let foreignScope (edit : Norm → Norm) : Option Bool := do
    let r ← row 81 "1" edit
    guard (r.kind == .power && r.who == "中华人民共和国主席" &&
      r.what == "代表中华人民共和国，进行国事活动，接受外国使节；派遣和召回驻外全权代表，批准和废除同外国缔结的条约和重要协定")
    let whole ← if r.cond == ["根据全国人民代表大会常务委员会的决定（派遣和召回驻外全权代表、批准和废除条约和重要协定）"] then some false
      else if r.cond == ["所有行为均须根据全国人民代表大会常务委员会的决定"] then some true else none
    return [true,false].all fun d =>
      foreignPower .president .receiveEnvoy (.ofBool d) .established .established .established == .ofBool (!whole || d) &&
      foreignPower .president .dispatchEnvoy (.ofBool d) .established .established .established == .ofBool d
  let deputy (edit : Norm → Norm) : Option Bool := do
    let assistance ← row 82 "1" id
    let r ← row 82 "2" edit
    guard (assistance.kind == .duty && assistance.what == "协助主席工作" && assistance.cond.isEmpty &&
      r.kind == .permission && r.who == assistance.who && r.who == "中华人民共和国副主席" && r.cond == ["受主席的委托"])
    let limited ← if r.what == "代行主席的部分职权" then some true else if r.what == "代行主席的全部职权" then some false else none
    return assistsPresident .vicePresident .president && [true,false].all fun inside => entrustedExercise .vicePresident .president .established (.ofBool inside) ==
      .ofBool (!limited || inside)
  let continuity (edit : Norm → Norm) : Option Bool := do
    let r ← row 83 "1" edit
    guard (r.kind == .other && r.who == "中华人民共和国主席、副主席" && r.cond.isEmpty &&
      r.what == "行使职权到下届全国人民代表大会选出的主席、副主席就职为止")
    let inauguration ← if r.when == "到下届全国人民代表大会选出的主席、副主席就职为止" then some true
      else if r.when == "到选出继任者时为止" then some false else none
    return [true,false].all fun sworn => continuesUntilInauguration (.ofBool sworn) == .ofBool (inauguration && !sworn)
  let vacancies (editChair : Norm → Norm) : Option Bool := do
    let v ← row 84 "1" id
    let n ← row 84 "2" id
    let [both,original] ← (src constitution.edition 84 "3").decode some | none
    let chair := editChair original
    guard ([v,n,both,chair].all (·.kind == .procedure) && v.who == "中华人民共和国副主席" &&
      v.what == "继任主席的职位" && v.cond == ["中华人民共和国主席缺位"] &&
      n.who == "全国人民代表大会" && n.what == "补选副主席" && n.cond == ["中华人民共和国副主席缺位"] &&
      both.who == n.who && both.what == "补选主席、副主席" && both.cond == ["中华人民共和国主席、副主席都缺位"] &&
      chair.who == "全国人民代表大会常务委员会委员长" && chair.what == "暂时代理主席职位" &&
      chair.cond == ["主席、副主席都缺位","在补选以前"] && chair.when == "在补选以前")
    return vacancyStep .viceSucceeds .established .negated .undetermined == .established &&
      vacancyStep .electVice .negated .established .undetermined == .established &&
      vacancyStep .electBoth .established .established .negated == .established &&
      vacancyStep .chairActsTemporarily .established .established .negated == .negated
  [termLine edition_1982 == some previous,
   termLine edition_2004 == some previous,
   termLine edition_2018 == some (term ++ "。"),
   amendment_2018.contains ("宪法第七十九条第三款“" ++ previous ++ "”修改为：“" ++ term ++ "。”"),
   satisfiesExpressCeiling (CnLaw.Edition.select .enacted1982) 2 == some true,
   satisfiesExpressCeiling (CnLaw.Edition.select .amended2004) 3 == some false,
   satisfiesExpressCeiling (CnLaw.Edition.select .amended2018) 3 == none,
   src "2004-03-14" 79 "3" == .unavailableEdition,
   termAmendment satisfiesExpressCeiling (CnLaw.Edition.select .amended2004) edition_2004 3 == some true,
   termAmendment satisfiesExpressCeiling (CnLaw.Edition.select .amended2018) edition_2018 3 == some true,
   termAmendment (fun _ => satisfiesExpressCeiling (CnLaw.Edition.select .amended2004)) (CnLaw.Edition.select .amended2018) edition_2018 3 == some false,
   termAmendment satisfiesExpressCeiling (CnLaw.Edition.select .amended2018) "" 3 == none,
   eligibility id == some true,
   eligibility (fun r => {r with cond := r.cond.reverse}) == some true,
   eligibility (fun r => {r with cond := r.cond.map (·.replace "权和被" "权或者被")}) == some false,
   eligibility (fun r => {r with cond := r.cond.take 2}) == none,
   candidate .established .established .established none == .undetermined,
   promulgation id == some true,
   promulgation (fun r => {r with cond := ["主席自行决定"]}) == some false,
   promulgation (fun r => {r with cond := []}) == none,
   exercise .president .promulgate npcOrgId (fun _ _ => .undetermined) == .undetermined,
   exercise .president .promulgate npcOrgId (fun _ a => if a == .issuePardon then .established else .undetermined) == .undetermined,
   exercise .vicePresident .promulgate npcOrgId (fun _ _ => .established) == .negated,
   historical edition_2004 " " previous,
   historical edition_2018 "　" (term ++ "。"),
   institutional == some true,
   sameTerm 5 5 && !sameTerm 4 5,
   continuingText edition_2004 " ",
   continuingText edition_2018 "　",
   foreignScope id == some true,
   foreignScope (fun r => {r with cond := ["所有行为均须根据全国人民代表大会常务委员会的决定"]}) == some false,
   foreignPower .president .ratifyAgreement .established .established .established .undetermined == .undetermined,
   deputy id == some true,
   deputy (fun r => {r with what := "代行主席的全部职权"}) == some false,
   deputy (fun r => {r with cond := []}) == none,
   continuity id == some true,
   continuity (fun r => {r with when := "到选出继任者时为止"}) == some false,
   vacancies id == some true,
   vacancies (fun r => {r with cond := r.cond.take 1}) == none,
   vacancyStep .chairActsTemporarily .established .undetermined .established == .undetermined,
   assistsPresident .vicePresident .president && !assistsPresident .president .vicePresident,
   exercise .president (.appointOrRemove .courtPresident) npcOrgId (fun _ _ => .established) == .negated,
   exercise .president (.appointOrRemove .premier) npcOrgId (fun _ _ => .established) == .established,
   exercise .president .promulgate stateCouncilOrgId (fun _ _ => .established) == .negated,
   candidate .undetermined .negated .established (some 45) == .negated,
   continuesUntilInauguration .undetermined == .undetermined,
   entrustedExercise .vicePresident .president .undetermined .established == .undetermined]
end CnLaw.Semantics.Constitution.Presidency
end

section
namespace CnLaw.Semantics.Constitution.CommitteeLists
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.CommitteeLists
open CnLaw.Semantics.OrganizationAuthority
open NormSemanticsPilot (lookup)
-- Read only between neighboring article headings; both paragraphs are compared
-- against the model lists without substituting the 2018 Norm for a historical one.
-- Control for the neighboring provision retained between the two editions.
-- Normalize only the separator following the article number.

private def readOffice : String → Option OfficeClass
  | "国家行政机关" => some .administration
  | "监察机关" => some .supervision
  | "审判机关" => some .adjudication
  | "检察机关" => some .prosecution
  | _ => none
private def readTarget : String → Option OversightTarget
  | "国务院" => some .stateCouncil
  | "中央军事委员会" => some .militaryCommission
  | "国家监察委员会" => some .supervisionCommission
  | "最高人民法院" => some .supremeCourt
  | "最高人民检察院" => some .supremeProcuratorate
  | _ => none
private def items {α : Type} (pre post s : String) (read : String → Option α) : Option (List α) := do
  guard (s.startsWith pre && s.endsWith post)
  let body := ((s.dropPrefix pre).dropSuffix post).toString
  ((body.replace "和" "、").splitOn "、").mapM read
private def offices (s : String) := items "不得担任" "的职务" s readOffice
private def targets (s : String) := items "监督" "的工作" s readTarget
private def same {α : Type} [DecidableEq α] (a b : List α) := decide (a.Perm b)
private def clean (r : Norm) := r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
  r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty

def incompatibilityBindingReview (binding : CnLaw.LegalModel (List OfficeClass))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (source : CnLawNormVerify.Lookup) (edit : Norm → Norm) : Option Bool :=
    source.decode fun rs => do
      let [original] := rs | none
      let r := edit original
      guard (clean r && r.quote == binding.quotation && r.kind == .prohibition)
      let xs ← offices r.what
      guard (r.who == "全国人民代表大会常务委员会的组成人员" || r.who == "全国人民代表大会代表")
      return r.who == "全国人民代表大会常务委员会的组成人员" && same xs binding.expected
  let input := lookup binding.provision constitution
  let check := compare input
  [check id == some true,
   check (fun r => {r with who := "全国人民代表大会代表"}) == some false,
   check (fun r => {r with what := r.what.replace "监察机关、" ""}) == some false,
   check (fun r => {r with what := r.what.replace "监察机关、审判机关" "审判机关、监察机关"}) == some true,
   check (fun r => {r with what := r.what.replace "监察机关" "某机关"}) == none,
   check (fun r => {r with what := r.what.replace "监察机关" "审判机关"}) == some false,
   check (fun r => {r with quote := ""}) == none,
   check (fun r => {r with kind := .power}) == none,
   compare (lookup binding.provision {constitution with edition := "missing-edition"}) id == none,
   compare (lookup binding.provision {constitution with items := []}) id == none,
   expressIncompatibility (CnLaw.Edition.select .amended2018) (some .supervision) .established .undetermined == .undetermined,
   expressIncompatibility (CnLaw.Edition.select .amended2004) (some .supervision) .established .established == .negated]


/-- 同一份第65条原文独立支持兼职清单及实际条件模型；共享出处不等于事实成立。 -/
def incompatibilityConditionsModelBindingReview
    (model : CnLaw.LegalModel (Option OfficeClass → FactStatus → FactStatus → FactStatus))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let decoded (snapshot : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option (List OfficeClass) := do
    (lookup model.provision snapshot).decode fun rs => do
      let [original] := rs | none
      let r := edit original
      guard (r.quote == model.quotation && r.kind == .prohibition &&
        r.who == "全国人民代表大会常务委员会的组成人员" && clean r)
      offices r.what
  let agrees := (decoded constitution id).map fun xs =>
    [OfficeClass.administration,.supervision,.adjudication,.prosecution].all fun office =>
      model.expected (some office) .established .established == .ofBool (xs.contains office)
  [model.readingCompleteness == some true,
   model.provision == incompatibilityBinding.provision && model.quotation == incompatibilityBinding.quotation,
   agrees == some true,
   decoded constitution (fun r => {r with what := "不得担任国家行政机关、审判机关和检察机关的职务"}) ==
     some [.administration,.adjudication,.prosecution],
   (decoded constitution (fun r => {r with what := "不得担任国家行政机关、审判机关和检察机关的职务"})).map
      (fun xs => model.expected (some .supervision) .established .established == .ofBool (xs.contains .supervision)) == some false,
   decoded constitution (fun r => {r with who := "全国人民代表大会代表"}) == none,
   decoded {constitution with edition := "wrong-edition"} id == none,
   model.expected (some .supervision) .undetermined .established == .undetermined,
   model.expected (some .supervision) .established .undetermined == .undetermined,
   model.expected none .established .established == .undetermined,
   historicIncompatibilityConditionsModelBinding.provision == historicIncompatibilityBinding.provision,
   lookup historicIncompatibilityConditionsModelBinding.provision constitution == .unavailableEdition,
   historicIncompatibilityConditionsModelBinding.expected (some .supervision) .established .established == .negated,
   lookup ({model with reading := incompatibilityReading (CnLaw.Edition.select .amended2004)}).provision constitution == .unavailableEdition]

def oversightBindingReview (binding : CnLaw.LegalModel (List OversightTarget))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (source : CnLawNormVerify.Lookup) (edit : Norm → Norm) : Option Bool :=
    source.decode fun rs => do
      let [original] := rs.filter (·.quote.startsWith "（六）") | none
      let r := edit original
      guard (r.quote == binding.quotation && r.kind == .power && r.who == "全国人民代表大会常务委员会" && clean r)
      return same (← targets r.what) binding.expected
  let input := lookup binding.provision constitution
  let check := compare input
  [check id == some true,
   check (fun r => {r with what := r.what.replace "国家监察委员会、" ""}) == some false,
   check (fun r => {r with what := r.what.replace "国务院、中央军事委员会" "中央军事委员会、国务院"}) == some true,
   check (fun r => {r with what := r.what.replace "国家监察委员会" "国务院"}) == some false,
   check (fun r => {r with what := r.what.replace "国家监察委员会" "某机关"}) == none,
   check (fun r => {r with who := "全国人民代表大会"}) == none,
   check (fun r => {r with kind := .prohibition}) == none,
   compare (lookup binding.provision {constitution with items := []}) id == none,
   (input.decode fun rs => compare (.found (rs ++ rs)) id) == none,
   hasListedOversight (CnLaw.Edition.select .amended2018) npcOrgId .supervisionCommission == false]

def committeeListsNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2004 edition_2018 : String) : List Bool :=
  let historical (edition : Edition) (text : String) : Option Bool := do
    let lines := text.splitOn "\n"
    let articleBody := fun (start stop : String) =>
      ((lines.dropWhile (!·.startsWith start)).drop 1).takeWhile (!·.startsWith stop)
    let [a] := (articleBody "第六十五条" "第六十六条").filter (·.startsWith "全国人民代表大会常务委员会的组成人员不得") | none
    let [b] := (articleBody "第六十七条" "第六十八条").filter (·.startsWith "（六）") | none
    let xs ← offices ((a.dropPrefix "全国人民代表大会常务委员会的组成人员").dropSuffix "。").toString
    let ys ← targets ((b.dropPrefix "（六）").dropSuffix "；").toString
    return same xs (incompatibleOffices edition) && same ys (oversightTargets edition)
  let oldText := edition_2004
  let newText := edition_2018
  let termParagraphs (text : String) : List String :=
    let lines := (text.splitOn "\n").dropWhile (!·.startsWith "第六十六条")
    (lines.takeWhile (!·.startsWith "第六十七条")).map fun s =>
      ((s.dropPrefix "第六十六条").dropPrefix "　").toString.trimAscii.toString
  let termText := ["全国人民代表大会常务委员会每届任期同全国人民代表大会每届任期相同，它行使职权到下届全国人民代表大会选出新的常务委员会为止。",
    "委员长、副委员长连续任职不得超过两届。"]
  [termParagraphs oldText == termText,
   termParagraphs newText == termText,
   termParagraphs (oldText.replace "委员长、副委员长连续任职" "委员长连续任职") != termText,
   historical (CnLaw.Edition.select .amended2004) oldText == some true,
   historical (CnLaw.Edition.select .amended2018) newText == some true,
   historical (CnLaw.Edition.select .amended2018) oldText == some false,
   historical (CnLaw.Edition.select .amended2004) newText == some false,
   lookup ⟨.registered constitution.law, "2004-03-14", ⟨65,0⟩, "8"⟩ constitution == .unavailableEdition]
end CnLaw.Semantics.Constitution.CommitteeLists
end

section
namespace CnLaw.Semantics.Constitution.CommitteePersonnel
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteePersonnel
open NormSemanticsPilot (lookup)
-- Office names are reviewed in the context of their own clause; e.g. 委员
-- in item 11 denotes a member of the supervision commission.
-- A submission for a different path supplies no evidence of the underlying
-- provincial appointment/removal. The clause does not specify personal qualifications.

private def decodeBasis (name : String) : Option Basis :=
  match name with
  | "国务院总理的提名" => some (.nomination .premier)
  | "中央军事委员会主席的提名" => some (.nomination .militaryChair)
  | "国家监察委员会主任的提请" => some (.submission .supervisionDirector)
  | "最高人民法院院长的提请" => some (.submission .courtPresident)
  | "最高人民检察院检察长的提请" => some (.submission .procuratorGeneral)
  | _ => none
private def officeNames (i : Nat) : List String :=
  match i with
  | 0 => ["部长","委员会主任","审计长","秘书长"]
  | 1 => ["中央军事委员会其他组成人员"]
  | 2 => ["国家监察委员会副主任","委员"]
  | 3 => ["最高人民法院副院长","审判员","审判委员会委员","军事法院院长"]
  | 4 => ["最高人民检察院副检察长","检察员","检察委员会委员","军事检察院检察长"]
  | _ => []
private def comparePersonnelRoute (i : Nat) (offices : List Office) (quote : String)
    (expectedRoute : Office → Option Route) (r : Norm) : Option Bool := do
  let recess := "在全国人民代表大会闭会期间"
  guard (r.kind == .power && r.who == "全国人民代表大会常务委员会" && r.quote == quote &&
    r.exc.isEmpty && r.amt.isEmpty && r.when.isEmpty && r.refs.isEmpty && r.scope.isEmpty)
  let hasRecess ← if r.cond == [recess] then some true else if r.cond.isEmpty then some false else none
  let clause := r.what.dropPrefix (recess ++ "，")
  guard (clause.startsWith "根据")
  let stem := (clause.dropPrefix "根据").toString
  let name :: tail := stem.splitOn "，" | none
  let content := String.intercalate "，" tail
  let basis ← decodeBasis name
  let verb ← if content.startsWith "决定" then some Action.decideCandidate
    else if content.startsWith "任免" then some .appointOrRemove else none
  let limbs := (content.drop 2).toString.splitOn "，并且"
  let main ← limbs.head?
  let names ← if i < 2 then do
      guard (main.endsWith "的人选")
      pure (main.dropSuffix "的人选").toString
    else pure main
  guard (if i == 4 then limbs.tail == ["批准省、自治区、直辖市的人民检察院检察长的任免"] else limbs.tail.isEmpty)
  let decoded ← ((names.replace "和" "、").splitOn "、").mapM fun n =>
    ((officeNames i).zip offices).lookup n
  let expectedOffices := if i == 4 then offices.filter (· != .provincialProcuratorHead) else offices
  if !(decide (decoded.Perm expectedOffices)) then return false
  return offices.all fun o =>
    let provincial := o == .provincialProcuratorHead
    expectedRoute o == some ⟨i + 9, if provincial then .approveAppointmentOrRemoval else verb,
      if provincial then .provincialAppointmentOrRemoval else basis, hasRecess⟩ &&
    r.what.startsWith (recess ++ "，") == hasRecess

def cabinetRouteBindingReview (binding : CnLaw.LegalModel (Office → Option Route))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let offices : List Office := [.cabinet .minister,.cabinet .commissionDirector,.cabinet .auditorGeneral,.cabinet .secretaryGeneral]
  let check (source : CnLawNormVerify.Lookup) (edit : Norm → Norm) : Option Bool := do
    let rs ← source.decode some
    let [r] := rs.filter (·.quote == binding.quotation) | none
    comparePersonnelRoute 0 offices binding.quotation binding.expected (edit r)
  let input := lookup binding.provision constitution
  [check input id == some true,
   check input (fun r => {r with what := r.what.replace "部长、委员会主任" "委员会主任、部长"}) == some true,
   check input (fun r => {r with what := r.what.replace "国务院总理" "中央军事委员会主席"}) == some false,
   check input (fun r => {r with what := r.what.replace "部长、" ""}) == some false,
   check input (fun r => {r with who := "全国人民代表大会"}) == none,
   check input (fun r => {r with what := r.what.replace "国务院总理的提名" "提名"}) == none,
   check (lookup binding.provision {constitution with items := []}) id == none,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId (.cabinet .minister) .decideCandidate .negated (fun _ => .established) == some .negated,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId (.cabinet .minister) .decideCandidate .established (fun _ => .undetermined) == some .undetermined]

def committeePersonnelNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 : String) : List Bool :=
  let recess := "在全国人民代表大会闭会期间"
  let chairText := "根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选"
  let cabinetText := "根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选"
  let supervision := "根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员"
  let court := "根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长"
  let prosecution := "根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免"
  let labels := ["（九）","（十）","（十一）","（十二）","（十三）"]
  let texts := [recess ++ "，" ++ cabinetText,recess ++ "，" ++ chairText,supervision,court,prosecution]
  let groups : List (List Office) := [[.cabinet .minister,.cabinet .commissionDirector,.cabinet .auditorGeneral,.cabinet .secretaryGeneral],
    [.militaryOtherMember],[.supervisionDeputy,.supervisionMember],[.courtDeputy,.judge,.judicialCommittee,.militaryCourtHead],
    [.procuratorDeputy,.procurator,.procuratorialCommittee,.militaryProcuratorHead,.provincialProcuratorHead]]
  let passage (text : String) := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 9).take 5
  let numbered (xs : List String) := labels.zipWith (fun n body => n ++ body ++ "；") xs
  let agrees (i : Nat) (edit : Norm → Norm) : Option Bool := do
    let quote ← (numbered texts)[i]?
    let offices ← groups[i]?
    let rs ← (lookup cabinetRouteBinding.provision constitution).decode some
    let [n] := rs.filter (·.quote == quote) | none
    let r := edit n
    comparePersonnelRoute i offices quote (route (CnLaw.Edition.select .amended2018)) r
  [passage edition_2018 == numbered texts,
   passage edition_2004 == numbered ([recess ++ "，" ++ cabinetText,recess ++ "，" ++ chairText,court,prosecution,"决定驻外全权代表的任免"]),
   route (CnLaw.Edition.select .amended2004) .supervisionDeputy == none,
   ((route (CnLaw.Edition.select .amended2004) .judge).map Route.item, (route (CnLaw.Edition.select .amended2004) .procurator).map Route.item) == (some 11,some 12),
   [1,2,3,4].all fun i => agrees i id == some true,
   agrees 3 (fun r => {r with what := r.what.replace "审判员、" ""}) == some false,
   agrees 2 (fun r => {r with cond := [recess]}) == some false,
   agrees 2 (fun r => {r with what := r.what.replace "任免" "决定"}) == some false,
   agrees 3 (fun r => {r with what := r.what.replace "最高人民法院院长的提请" "提请"}) == none,
   agrees 4 (fun r => {r with what := r.what.replace "并且批准" "并且任免"}) == none,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId .judge .appointOrRemove .negated (fun _ => .undetermined) == some .undetermined,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId .supervisionMember .appointOrRemove .negated (fun _ => .established) == some .established,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId .provincialProcuratorHead .appointOrRemove .established (fun _ => .established) == some .negated,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId .provincialProcuratorHead .approveAppointmentOrRemoval .negated (fun b => if b == .submission .procuratorGeneral then .established else .undetermined) == some .undetermined,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId .provincialProcuratorHead .approveAppointmentOrRemoval .negated (fun b => if b == .provincialAppointmentOrRemoval then .established else .undetermined) == some .established]
end CnLaw.Semantics.Constitution.CommitteePersonnel
end

section
namespace CnLaw.Semantics.Constitution.CommitteeWork
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution CnLaw.Semantics.OrganizationAuthority CommitteeWork
open NormSemanticsPilot (lookup)
-- Each of these input pairs is assessed for one transaction; either negative
-- premise blocks the express route, and a missing premise alone never grants it.

def committeeWorkNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 : String) : List Bool :=
  let src (a : Nat) (p : String) := lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution
  let quotes (a : Nat) (p : String) := (src a p).decode fun rs => some (String.join (rs.map Norm.quote))
  let paragraphs := [(68,"1","第六十八条"),(68,"2",""),(69,"1","第六十九条"),(70,"1","第七十条"),
    (70,"2",""),(71,"1","第七十一条"),(71,"2","")]
  let checkedText (text : String) (old : Bool) :=
    let ls := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十八条")).takeWhile (!·.startsWith "第七十二条"))
    ls.length == paragraphs.length && (ls.zip paragraphs).all fun (line,(a,p,h)) =>
      (quotes a p).any fun q =>
        let q := if old && a == 70 && p == "1" then q.replace "宪法和法律委员会" "法律委员会" else q
        line == (if h.isEmpty then "" else h ++ (if old then " " else "　")) ++ q
  let row (a : Nat) (p : String) (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let rs ← (src a p).decode some
    let n ← rs[i]?
    let r := edit n
    guard (r.quote == n.quote && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.refs.isEmpty && r.amt.isEmpty)
    return r
  let office : String → Option StandingCommitteeTerm.Office
    | "全国人民代表大会常务委员会委员长" | "委员长" => some .chair
    | "副委员长" => some .viceChair
    | "秘书长" => some .secretaryGeneral
    | _ => none
  let officers (edit : Norm → Norm) : Option Bool := do
    let leader ← row 68 "1" 0 edit
    let assistants ← row 68 "1" 1 id
    let meeting ← row 68 "2" 0 id
    guard (leader.kind == .power && assistants.kind == .duty && meeting.kind == .procedure && meeting.quote == chairMeetingBinding.quotation &&
      [leader,assistants,meeting].all (·.cond.isEmpty) &&
      leader.what == "主持全国人民代表大会常务委员会的工作，召集全国人民代表大会常务委员会会议" &&
      assistants.what == "协助委员长工作" && meeting.what == "组成委员长会议，处理全国人民代表大会常务委员会的重要日常工作")
    let head ← office leader.who
    let aides ← (assistants.who.splitOn "、").mapM office
    let members ← (meeting.who.splitOn "、").mapM office
    return officerTask head .preside && officerTask head .convene && aides.all (officerTask · .assist) &&
      decide (members.Perm chairMeetingBinding.expected)
  let specialty (edit : Norm → Norm) : Option Bool := do
    let r ← row 70 "1" 0 edit
    guard (r.kind == .power && r.who == "全国人民代表大会" && r.cond.isEmpty)
    let pre := "设立民族委员会、"
    let post := "、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会"
    guard (r.what.startsWith pre && r.what.endsWith post)
    let name := ((r.what.dropPrefix pre).dropSuffix post).toString
    let committee ← if name == "宪法和法律委员会" then some Specialty.constitutionAndLaw
      else if name == "法律委员会" then some .law else none
    return establish (CnLaw.Edition.select .amended2018) npcOrgId committee .undetermined == .established
  let proposalWork (edit : Norm → Norm) : Option Bool := do
    let leader ← row 70 "1" 1 id
    let r ← row 70 "2" 0 edit
    guard (leader.kind == .procedure && leader.who == "各专门委员会" &&
      leader.what == "受全国人民代表大会常务委员会的领导" && leader.cond == ["在全国人民代表大会闭会期间"] &&
      r.kind == .duty && r.who == "各专门委员会" && r.cond == ["在全国人民代表大会和全国人民代表大会常务委员会领导下"])
    let relatedOnly ← if r.what == "研究、审议和拟订有关议案" then some true
      else if r.what == "研究、审议和拟订所有议案" then some false else none
    return recessLeadership npcscOrgId .established == .established &&
      [ProposalTask.research,.deliberate,.draft].all fun t => [true,false].all fun related =>
        committeeProposalTask t (.ofBool related) .established == .ofBool (!relatedOnly || related)
  let accountability (edit : Norm → Norm) : Option Bool := do
    let r ← row 69 "1" 0 edit
    guard (r.who == "全国人民代表大会常务委员会" && r.cond.isEmpty)
    guard (r.kind == .power || r.kind == .duty)
    let target ← if r.what == "对全国人民代表大会负责并报告工作" then some npcOrgId
      else if r.what == "对国务院负责并报告工作" then some stateCouncilOrgId else none
    return r.kind == .duty && [Accountability.beResponsible,.reportWork].all (owes npcscOrgId target)
  let inquiry (edit : Norm → Norm) : Option Bool := do
    let r ← row 71 "1" 0 edit
    guard (r.kind == .power && r.cond == ["认为必要的时候"] &&
      r.what == "组织关于特定问题的调查委员会，并且根据调查委员会的报告，作出相应的决议")
    let actors ← (r.who.splitOn "和").mapM fun name =>
      if name == "全国人民代表大会" then some npcOrgId
      else if name == "全国人民代表大会常务委员会" then some npcscOrgId
      else if name == "国务院" then some stateCouncilOrgId else none
    return [npcOrgId,npcscOrgId,stateCouncilOrgId].all fun actor =>
      mayOrganizeInquiry actor .established .established == .ofBool (actors.contains actor) &&
        inquiryResolution actor .established .established == .ofBool (actors.contains actor)
  let material (edit : Norm → Norm) : Option Bool := do
    let r ← row 71 "2" 0 edit
    guard (r.kind == .duty && r.cond == ["调查委员会进行调查的时候"] &&
      r.what == "有义务向调查委员会提供必要的材料")
    let relatedOnly ← if r.who == "一切有关的国家机关、社会团体和公民" then some true
      else if r.who == "一切国家机关、社会团体和公民" then some false else none
    return [Supplier.stateOrgan,.socialGroup,.citizen].all fun s => [true,false].all fun related =>
      owesMaterial s .established (.ofBool related) .established .established == .ofBool (!relatedOnly || related)
  let statuses := [FactStatus.established,.negated,.undetermined]
  [checkedText edition_2018 false,
   checkedText edition_2004 true,
   officers id == some true,
   officers (fun r => {r with who := "副委员长"}) == some false,
   chairMeetingWork .undetermined .established == .undetermined,
   specialty id == some true,
   specialty (fun r => {r with what := r.what.replace "宪法和法律委员会" "法律委员会"}) == some false,
   establish (CnLaw.Edition.select .amended2004) npcOrgId .law .undetermined == .established,
   establish (CnLaw.Edition.select .amended2018) npcOrgId .other .undetermined == .undetermined,
   proposalWork id == some true,
   proposalWork (fun r => {r with what := r.what.replace "有关" "所有"}) == some false,
   proposalWork (fun r => {r with cond := []}) == none,
   accountability id == some true,
   accountability (fun r => {r with kind := .power}) == some false,
   accountability (fun r => {r with what := r.what.replace "全国人民代表大会" "国务院"}) == some false,
   inquiry id == some true,
   inquiry (fun r => {r with who := "全国人民代表大会常务委员会和全国人民代表大会"}) == some true,
   inquiry (fun r => {r with who := r.who ++ "和国务院"}) == some false,
   inquiry (fun r => {r with cond := []}) == none,
   inquiry (fun r => {r with what := r.what.replace "根据调查委员会的报告，" ""}) == none,
   inquiryResolution npcOrgId .undetermined .established == .undetermined,
   material id == some true,
   material (fun r => {r with who := r.who.replace "有关的" ""}) == some false,
   material (fun r => {r with what := r.what.replace "必要的" ""}) == none,
   owesMaterial .citizen .established .established .undetermined .established == .undetermined,
   statuses.all fun necessity => statuses.all fun specific => mayOrganizeInquiry npcscOrgId necessity specific == necessity.and specific,
   statuses.all fun report => statuses.all fun corresponding => inquiryResolution npcOrgId report corresponding == report.and corresponding,
   owesMaterial .stateOrgan .established .established .established .negated == .negated,
   owesMaterial .socialGroup .negated .established .established .established == .negated,
   owesMaterial .other .established .established .established .established == .negated,
   committeeProposalTask .deliberate .established .undetermined == .undetermined,
   recessLeadership npcOrgId .established == .negated]
end CnLaw.Semantics.Constitution.CommitteeWork
end

import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment

/-! 宪法第97至99条：代表选举、届期、地方人大职权。第100条的不抵触条件另行建模。 -/
namespace CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers
open CnLaw CnLaw.Organization

/-! ## 形式化模型 -/

inductive District where
  | province | municipality | dividedCity | county | undividedCity | municipalDistrict
  | township | ethnicTownship | town
  deriving DecidableEq

inductive Election where | direct | lowerCongress deriving DecidableEq

def directDistricts : List District := [.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town]
def indirectDistricts : List District := [.province,.municipality,.dividedCity]

def electionMethod (d : District) : Election :=
  if directDistricts.contains d then .direct else .lowerCongress

inductive ElectionMatter where | allocation | method deriving DecidableEq
def statutoryElectionMatters : List ElectionMatter := [.allocation,.method]

inductive Edition where | enacted1982 | amended1993 | amended2004 | amended2018 deriving DecidableEq

def termYears (e : Edition) (d : District) : Nat :=
  match e with
  | .enacted1982 => if electionMethod d == .direct then 3 else 5
  | .amended1993 => if [District.township,.ethnicTownship,.town].contains d then 3 else 5
  | .amended2004 | .amended2018 => 5

inductive Function where
  | ensureCompliance | publishResolution | passResolution | reviewLocalPlan | decideLocalPlan
  | reviewDevelopmentPlan | approveDevelopmentPlan | reviewBudget | approveBudget
  | reviewExecutionReport | approveExecutionReport | alterCommitteeDecision | revokeCommitteeDecision
  | ethnicMeasure
  deriving DecidableEq

/-- 各事实对应同一拟议行为。第99条的条件按各款分别规定；
不适当、同级、行政区域、依法权限以及适合民族特点均须外部核定。 -/
def competence (f : Function) (level : Option Level) (district : Option District)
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

/-! ## 原文术语映射 -/
def districtFromText : String → Option District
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
def compareElection (r : Norm) : Option Bool := do
  guard (r.kind == .procedure && r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty && r.who.endsWith "的人民代表大会代表")
  let method ← match r.what with
    | "由下一级的人民代表大会选举" => some Election.lowerCongress
    | "由选民直接选举" => some .direct
    | _ => none
  let tokens := (r.who.dropEnd "的人民代表大会代表".length).toString.splitOn "、"
  CnLawNormVerify.compareEnumeration tokens districtFromText
    (if method == .direct then directDistricts else indirectDistricts)

def compareElectionMatters (r : Norm) : Option Bool := do
  guard (r.kind == .other && r.who == "地方各级人民代表大会代表" && r.cond.isEmpty &&
    r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let matters ← match r.what with
    | "代表名额和代表产生办法由法律规定" => some [ElectionMatter.allocation,.method]
    | "代表名额由法律规定" => some [.allocation]
    | _ => none
  return decide (matters.Perm statutoryElectionMatters)

def compareTerm (r : Norm) : Option Bool := do
  guard (r.kind == .other && r.who == "地方各级人民代表大会" && r.cond.isEmpty &&
    r.exc.isEmpty && r.scope.isEmpty && r.refs.isEmpty)
  let years ← match r.what,r.when,r.amt with
    | "每届任期五年","每届任期五年","五年" => some 5
    | "每届任期三年","每届任期三年","三年" => some 3
    | _,_,_ => none
  return (directDistricts ++ indirectDistricts).all fun d => termYears .amended2018 d == years

/-- 第99条第二款的审查批准权限。以各层级、地域输入核验范围。 -/
def compareBudgetScope (r : Norm) : Option Bool := do
  guard (r.kind == .power && r.what == "审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告" &&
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
  return [Level.belowCounty,.county,.aboveCounty].all fun l => [true,false].all fun inside =>
    [Function.reviewDevelopmentPlan,.approveDevelopmentPlan,.reviewBudget,.approveBudget,.reviewExecutionReport,.approveExecutionReport].all fun f =>
      competence f (some l) none (.ofBool inside) .undetermined .undetermined .undetermined .undetermined ==
        .ofBool (levels.contains l && (!regional || inside))

/-- 第99条第一款和第三款的限定，按实际被修饰的权限核验。 -/
def compareConditionalPower (r : Norm) : Option Bool := do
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
def compareCommitteeReview (r : Norm) : Option Bool := do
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

/-! ## 模型回归 -/
example : termYears .enacted1982 .county = 3 := by decide
example : termYears .amended1993 .county = 5 := by decide
example : termYears .amended2004 .township = 5 := by decide
example : competence .revokeCommitteeDecision (some .county) none .undetermined .undetermined .established .undetermined .undetermined = .undetermined := by decide
/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

def deputiesRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 amendment_1993 amendment_2004 : String) : List Bool :=
  let rows (a : Nat) (p : String) :=
    (lookup ⟨constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some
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
   check 97 "1" 1 compareElection (fun r => {r with who := r.who.replace "民族乡、" ""}) == some false,
   check 97 "1" 1 compareElection (fun r => {r with who := "待核层级的人民代表大会代表"}) == none,
   check 97 "2" 0 compareElectionMatters id == some true,
   check 97 "2" 0 compareElectionMatters (fun r => {r with what := "代表名额由法律规定"}) == some false,
   check 98 "1" 0 compareTerm id == some true,
   check 98 "1" 0 compareTerm (fun r => {r with what := "每届任期三年", when := "每届任期三年", amt := "三年"}) == some false,
   check 98 "1" 0 compareTerm (fun r => {r with amt := ""}) == none,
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
   anchored edition_1982 "　" original,
   anchored edition_2004 " " current,
   anchored edition_2018 "　" current,
   amendment_1993.contains (original ++ "\"修改为：\"" ++ middle),
   amendment_2004.contains (middle ++ "\"修改为：\"" ++ current),
   lookup ⟨constitution.law,"2004-03-14",⟨98,0⟩,"1"⟩ constitution == .unavailableEdition]

end CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers

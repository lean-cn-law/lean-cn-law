import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.DeputiesAndPowers
import CnLaw.Semantics.Constitutional.Legislation.LocalLegislation

/-! 宪法第100条。2018年修正案第47条增列设区的市地方性法规制定权。 -/
namespace CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation
open CnLaw CnLaw.Organization
open DeputiesAndPowers (Edition)

/-! ## 形式化模型 -/
inductive Region where | province | municipality | dividedCity deriving DecidableEq
inductive Body where | congress | standingCommittee deriving DecidableEq
inductive HigherSource where | constitution | statute | administrativeRegulation | provincialRegulation
  deriving DecidableEq
inductive Procedure where | fileWithNationalSC | provincialApprovalBeforeEffect deriving DecidableEq

def expressRegions (edition : Edition) : List Region :=
  [.province,.municipality] ++ (if edition == .amended2018 then [.dividedCity] else [])
def expressBodies : List Body := [.congress,.standingCommittee]

def superiorSources (region : Region) : List HigherSource :=
  [.constitution,.statute,.administrativeRegulation] ++
    (if region == .dividedCity then [.provincialRegulation] else [])

def requiredProcedure (region : Region) : Procedure :=
  if region == .dividedCity then .provincialApprovalBeforeEffect else .fileWithNationalSC

/-- 仅核验本条明列制定权限及不抵触条件。相应法源的抵触认定须由外部证据提供。 -/
def competence (edition : Edition) (region : Region) (body : Body)
    (compatible : HigherSource → FactStatus) (statutoryScope : FactStatus) : FactStatus :=
  FactStatus.all ([.ofBool ((expressRegions edition).contains region && expressBodies.contains body),
    if region == .dividedCity then statutoryScope else .established] ++
    (superiorSources region).map compatible)

/-- 第2款生效前的批准由本省、自治区常委会作出；第1款备案另行核查。 -/
def proceduralCompliance (region : Region) (filedWithNationalSC approvedByOwnProvincialSCBeforeEffect : FactStatus) :=
  match requiredProcedure region with
  | .fileWithNationalSC => filedWithNationalSC
  | .provincialApprovalBeforeEffect => approvedByOwnProvincialSCBeforeEffect

/-- 2023年立法法的普通地方立法模型同时包含更多法定条件。
这里仅说明在该法已核定具备普通立法权限时，可满足本条相应兼容条件的布尔部分。 -/
def statutoryCompetence (region : Region) (facts : Legislation.LocalLegislation.LocalFacts) :=
  Legislation.LocalLegislation.ordinaryLocalCompetence
    (if region == .dividedCity then .city else .province) facts

/-! ## 原文术语映射 -/
def sourceFromText : String → Option HigherSource
  | "宪法" => some .constitution
  | "法律" => some .statute
  | "行政法规" => some .administrativeRegulation
  | "本省、自治区的地方性法规" => some .provincialRegulation
  | _ => none

/-! ## Norm–Semantics 对照接口 -/
def compare (expected : Procedure) (r : Norm) : Option Bool := do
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
  let expectedRegions := (expressRegions .amended2018).filter (fun a => requiredProcedure a == expected)
  return procedure == expected && decide (regions.Perm expectedRegions) && decide (bodies.Perm expressBodies) &&
    regions.all (fun a => decide (sources.Perm (superiorSources a)))

/-! ## 模型回归 -/
example : competence .amended2004 .dividedCity .congress (fun _ => .established) .established = .negated := by decide
example : competence .amended2018 .dividedCity .congress
  (fun s => if s == .provincialRegulation then .undetermined else .established) .established = .undetermined := by decide
example : proceduralCompliance .dividedCity .established .undetermined = .undetermined := by decide
/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

def localLegislationRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 amendment_2018 : String) : List Bool :=
  let lookupRow (p : String) :=
    (lookup ⟨constitution.law,constitution.edition,⟨100,0⟩,p⟩ constitution).decode some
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
   competence .amended2018 .dividedCity .congress (fun s => if s == .provincialRegulation then .negated else .established) .established == .negated,
   ((lines edition_1982).head?).map (fun s => (s.drop "第一百条　".length).toString) == firstQuote,
   ((lines edition_2004).head?).map (fun s => (s.drop "第一百条 ".length).toString) == firstQuote,
   ((lines edition_2018)[1]?) == secondQuote,
   secondQuote.any (fun q => amendment_2018.contains q),
   ((lines edition_2004)[1]?).any (·.startsWith "第一百零一条")]

end CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation

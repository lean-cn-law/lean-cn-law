import CnLawNormVerify.Comparison
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 2018年宪法第67条第18至22项对应2004年第17至21项。本模块核验全国人大常委会就所列事项作出决定的职权。 -/
namespace CnLaw.Semantics.Constitution.CommitteeDecisions
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

inductive Area where
  | nationwide | individualProvince | individualAutonomousRegion | individualMunicipality | subprovincial
  deriving DecidableEq, Repr

inductive Decision where
  | specialPardon | generalMobilization | partialMobilization | emergency (area : Area)
  | declarationOfWarState
  deriving DecidableEq, Repr

/-- 条约条件由外部证据确定，须核实为履行国际间共同防止侵略的特定条约所必需。 -/
def authority (actor : OrgId) (d : Decision) (recess armedInfringement treatyNecessity : FactStatus) :=
  if actor != npcscOrgId then .negated else
  match d with
  | .declarationOfWarState => recess.and (armedInfringement.or treatyNecessity)
  | .emergency .subprovincial => .negated
  | _ => .established

/-- 其他职权须有全国人大另行授予的依据。授权档案缺失或不匹配时结论待定；匹配后由内核核验时间、事项、地域和条件。 -/
def assessOtherPower (archive : List AuthorityGrant) (orgs : List OrgRecord)
    (id : String) (request : AuthorityRequest) : Option AuthorityDecision := do
  let g ← resolveGrantById archive id
  guard (request.actor == npcscOrgId && g.grantee == npcscOrgId && g.grantor == some npcOrgId)
  return evaluateAuthority orgs g request


/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteeDecisions
open NormSemanticsPilot (lookup)
-- Check ordering, omissions, duplications and the complete set of quotations.
-- Synthetic grant to test the reference mechanism, not evidence of an actual exercise.

def committeeDecisionsNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 : String) : List Bool :=
  let recess := "在全国人民代表大会闭会期间"
  let invasion := "国家遭受武装侵犯"
  let obligation := "必须履行国际间共同防止侵略的条约"
  let bodies := ["决定特赦",recess ++ "，如果遇到" ++ invasion ++ "或者" ++ obligation ++ "的情况，决定战争状态的宣布",
    "决定全国总动员或者局部动员","决定全国或者个别省、自治区、直辖市进入紧急状态","全国人民代表大会授予的其他职权"]
  let labels := ["（十七）","（十八）","（十九）","（二十）","（二十一）","（二十二）"]
  let numbered (offset : Nat) := (labels.drop offset).zipWith (fun n t => n ++ t ++ (if t == bodies.getLast! then "。" else "；")) bodies
  let article (text : String) := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 1).takeWhile (!·.startsWith "第六十八条")
  let current := article edition_2018
  let source := lookup ⟨constitution.law, constitution.edition, ⟨67,0⟩, "1"⟩ constitution
  let row (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let q ← (numbered 1)[i]?
    let rs ← source.decode some
    let [n] := rs.filter (·.quote == q) | none
    let r := edit n
    guard (r.quote == q && r.kind == .power && r.amt.isEmpty && r.scope.isEmpty &&
      r.when.isEmpty && r.exc.isEmpty && r.refs.isEmpty)
    return r
  let actor (s : String) : Option OrgId :=
    if s == "全国人民代表大会常务委员会" then some npcscOrgId
    else if s == "全国人民代表大会" then some npcOrgId else none
  let war (edit : Norm → Norm) : Option Bool := do
    let r ← row 1 edit
    let who ← actor r.who
    guard (some r.what == bodies[1]?)
    let [closed, grounds] := r.cond | none
    guard (closed == recess)
    let alternatives ← if grounds == invasion ++ "或者" ++ obligation ||
        grounds == obligation ++ "或者" ++ invasion then some true
      else if grounds == invasion ++ "并且" ++ obligation then some false else none
    let bs := [true,false]
    return bs.all fun c => bs.all fun a => bs.all fun t =>
      authority npcscOrgId .declarationOfWarState (.ofBool c) (.ofBool a) (.ofBool t) ==
        .ofBool (who == npcscOrgId && c && (if alternatives then a || t else a && t))
  let explicit (i : Nat) (edit : Norm → Norm) : Option Bool := do
    let r ← row i edit
    let who ← actor r.who
    guard r.cond.isEmpty
    let ds : List Decision ← match r.what with
      | "决定特赦" => some [.specialPardon]
      | "决定全国总动员或者局部动员" => some [.generalMobilization,.partialMobilization]
      | "决定局部动员" => some [.partialMobilization]
      | "决定全国或者个别省、自治区、直辖市进入紧急状态" =>
        some [.emergency .nationwide,.emergency .individualProvince,.emergency .individualAutonomousRegion,.emergency .individualMunicipality]
      | "决定县进入紧急状态" => some [.emergency .subprovincial]
      | _ => none
    let expected : List Decision ← match i with
      | 0 => some [.specialPardon]
      | 2 => some [.generalMobilization,.partialMobilization]
      | 3 => some [.emergency .nationwide,.emergency .individualProvince,.emergency .individualAutonomousRegion,.emergency .individualMunicipality]
      | _ => none
    return decide (ds.Perm expected) && ds.all fun d =>
      authority who d .undetermined .undetermined .undetermined == .established
  let residual (edit : Norm → Norm) : Option Bool := do
    let r ← row 4 edit
    let who ← actor r.who
    guard r.cond.isEmpty
    let grantor ← actor (r.what.dropSuffix "授予的其他职权").toString
    guard (r.what.endsWith "授予的其他职权")
    return who == npcscOrgId && grantor == npcOrgId
  let grant : AuthorityGrant :=
    {grantId := "test-only-67", source := .specificDelegation, grantor := some npcOrgId,
     grantee := npcscOrgId, allowedGranteeTypes := [orgTypeStandingCommittee], matters := ["example"],
     territory := .dynamicDivision cnNationalTerritoryId, begins := 20200101, ending := none,
     basis := {sourceKind := "synthetic", title := "fixture", citation := "fixture-only"}}
  let request : AuthorityRequest :=
    ⟨npcscOrgId,"example",20200102,.established,.established,.negated,false⟩
  [current.drop 17 == numbered 1,
   (article edition_2004).drop 16 == numbered 0,
   source.decode (some ∘ List.map Norm.quote) == some current,
   war id == some true,
   war (fun r => {r with cond := [recess,obligation ++ "或者" ++ invasion]}) == some true,
   war (fun r => {r with cond := [recess,invasion ++ "并且" ++ obligation]}) == some false,
   war (fun r => {r with cond := r.cond.drop 1}) == none,
   authority npcscOrgId .declarationOfWarState .established .negated .undetermined == .undetermined,
   [0,2,3].all fun i => explicit i id == some true,
   explicit 0 (fun r => {r with who := "全国人民代表大会"}) == some false,
   explicit 2 (fun r => {r with what := "决定局部动员"}) == some false,
   explicit 3 (fun r => {r with what := "决定县进入紧急状态"}) == some false,
   authority npcscOrgId (.emergency .subprovincial) .undetermined .undetermined .undetermined == .negated,
   residual id == some true,
   residual (fun r => {r with what := "全国人民代表大会常务委员会授予的其他职权"}) == some false,
   assessOtherPower [] empiricalOrgs grant.grantId request == none,
   assessOtherPower [{grant with grantor := some npcscOrgId}] empiricalOrgs grant.grantId request == none,
   (assessOtherPower [grant] empiricalOrgs grant.grantId request).any fun | .authorized .. => true | _ => false,
   assessOtherPower [grant] empiricalOrgs grant.grantId {request with matter := "other"} == some (.denied .outsideMatterScope),
   assessOtherPower [grant,grant] empiricalOrgs grant.grantId request == none,
   (assessOtherPower [grant] empiricalOrgs grant.grantId {request with inTerritory := .undetermined}).any fun | .undetermined .. => true | _ => false,
   authority npcscOrgId .declarationOfWarState .negated .established .established == .negated,
   authority npcscOrgId .declarationOfWarState .established .undetermined .established == .established]

end CnLaw.Semantics.Constitution.CommitteeDecisions

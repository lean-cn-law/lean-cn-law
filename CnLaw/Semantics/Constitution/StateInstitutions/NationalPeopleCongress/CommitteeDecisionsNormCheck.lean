-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDecisions

namespace NormSemanticsPilot.CommitteeDecisionsFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteeDecisions

private def recess := "在全国人民代表大会闭会期间"
private def invasion := "国家遭受武装侵犯"
private def obligation := "必须履行国际间共同防止侵略的条约"
private def bodies := ["决定特赦",recess ++ "，如果遇到" ++ invasion ++ "或者" ++ obligation ++ "的情况，决定战争状态的宣布",
  "决定全国总动员或者局部动员","决定全国或者个别省、自治区、直辖市进入紧急状态","全国人民代表大会授予的其他职权"]
private def labels := ["（十七）","（十八）","（十九）","（二十）","（二十一）","（二十二）"]
private def numbered (offset : Nat) := (labels.drop offset).zipWith (fun n t => n ++ t ++ (if t == bodies.getLast! then "。" else "；")) bodies
private def article (text : String) := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 1).takeWhile (!·.startsWith "第六十八条")
private def current := article (include_str "../../../../../corpus/constitution-history/edition-2018.txt")
#guard current.drop 17 == numbered 1
#guard (article (include_str "../../../../../corpus/constitution-history/edition-2004.txt")).drop 16 == numbered 0

private def source := lookup ⟨constitution.law, constitution.edition, ⟨67,0⟩, "1"⟩ constitution
-- Check ordering, omissions, duplications and the complete set of quotations.
#guard source.decode (some ∘ List.map Norm.quote) == some current
private def row (i : Nat) (edit : Norm → Norm) : Option Norm := do
  let q ← (numbered 1)[i]?
  let rs ← source.decode some
  let [n] := rs.filter (·.quote == q) | none
  let r := edit n
  guard (r.quote == q && r.kind == .power && r.amt.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.exc.isEmpty && r.refs.isEmpty)
  return r

private def actor (s : String) : Option OrgId :=
  if s == "全国人民代表大会常务委员会" then some npcscOrgId
  else if s == "全国人民代表大会" then some npcOrgId else none

private def war (edit : Norm → Norm) : Option Bool := do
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

#guard war id == some true
#guard war (fun r => {r with cond := [recess,obligation ++ "或者" ++ invasion]}) == some true
#guard war (fun r => {r with cond := [recess,invasion ++ "并且" ++ obligation]}) == some false
#guard war (fun r => {r with cond := r.cond.drop 1}) == none
#guard authority npcscOrgId .declarationOfWarState .established .negated .undetermined == .undetermined

private def explicit (i : Nat) (edit : Norm → Norm) : Option Bool := do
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

#guard [0,2,3].all fun i => explicit i id == some true
#guard explicit 0 (fun r => {r with who := "全国人民代表大会"}) == some false
#guard explicit 2 (fun r => {r with what := "决定局部动员"}) == some false
#guard explicit 3 (fun r => {r with what := "决定县进入紧急状态"}) == some false
#guard authority npcscOrgId (.emergency .subprovincial) .undetermined .undetermined .undetermined == .negated

private def residual (edit : Norm → Norm) : Option Bool := do
  let r ← row 4 edit
  let who ← actor r.who
  guard r.cond.isEmpty
  let grantor ← actor (r.what.dropSuffix "授予的其他职权").toString
  guard (r.what.endsWith "授予的其他职权")
  return who == npcscOrgId && grantor == npcOrgId
#guard residual id == some true
#guard residual (fun r => {r with what := "全国人民代表大会常务委员会授予的其他职权"}) == some false

-- Synthetic grant to test the reference mechanism, not evidence of an actual exercise.
private def grant : AuthorityGrant :=
  {grantId := "test-only-67", source := .specificDelegation, grantor := some npcOrgId,
   grantee := npcscOrgId, allowedGranteeTypes := [orgTypeStandingCommittee], matters := ["example"],
   territory := .dynamicDivision cnNationalTerritoryId, begins := 20200101, ending := none,
   basis := {sourceKind := "synthetic", title := "fixture", citation := "fixture-only"}}
private def request : AuthorityRequest :=
  ⟨npcscOrgId,"example",20200102,.established,.established,.negated,false⟩
#guard assessOtherPower [] empiricalOrgs grant.grantId request == none
#guard assessOtherPower [{grant with grantor := some npcscOrgId}] empiricalOrgs grant.grantId request == none
#guard (assessOtherPower [grant] empiricalOrgs grant.grantId request).any fun
  | .authorized .. => true | _ => false
#guard assessOtherPower [grant] empiricalOrgs grant.grantId {request with matter := "other"} ==
  some (.denied .outsideMatterScope)
#guard assessOtherPower [grant,grant] empiricalOrgs grant.grantId request == none
#guard (assessOtherPower [grant] empiricalOrgs grant.grantId {request with inTerritory := .undetermined}).any fun
  | .undetermined .. => true | _ => false
#guard authority npcscOrgId .declarationOfWarState .negated .established .established == .negated
#guard authority npcscOrgId .declarationOfWarState .established .undetermined .established == .established
end NormSemanticsPilot.CommitteeDecisionsFixtures

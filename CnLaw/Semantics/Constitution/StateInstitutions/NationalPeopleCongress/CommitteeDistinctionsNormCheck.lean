-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDistinctions

namespace NormSemanticsPilot.CommitteeDistinctionsFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteeDistinctions

private def bodies := ["决定驻外全权代表的任免","决定同外国缔结的条约和重要协定的批准和废除",
  "规定军人和外交人员的衔级制度和其他专门衔级制度","规定和决定授予国家的勋章和荣誉称号"]
private def labels := ["（十三）","（十四）","（十五）","（十六）","（十七）"]
private def numbered (offset : Nat) := (labels.drop offset).zipWith (fun n t => n ++ t ++ "；") bodies
private def anchored (text : String) (offset : Nat) :=
  ((((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop (13 + offset)).take 4) == numbered offset
#guard anchored (include_str "../../../../../corpus/constitution-history/edition-2004.txt") 0
#guard anchored (include_str "../../../../../corpus/constitution-history/edition-2018.txt") 1
#guard !anchored (include_str "../../../../../corpus/constitution-history/edition-2004.txt") 1

private def actions : List Action := [.decideAppointment,.decideRemoval,.decideRatification,
  .decideAbrogation,.prescribeSystem,.prescribeAward,.decideAward]
private def subjects : List (List Subject) := [[.representativeAbroad],[.treaty,.agreement],
  [.militaryRanks,.diplomaticRanks,.otherSpecialRanks],[.nationalMedal,.nationalHonor]]

private def decode (s : String) : Option (List Action × List Subject) :=
  match s with
  | "决定驻外全权代表的任免" => some ([.decideAppointment,.decideRemoval],[.representativeAbroad])
  | "决定同外国缔结的条约和重要协定的批准和废除" =>
    some ([.decideRatification,.decideAbrogation],[.treaty,.agreement])
  | "规定军人和外交人员的衔级制度和其他专门衔级制度" =>
    some ([.prescribeSystem],[.militaryRanks,.diplomaticRanks,.otherSpecialRanks])
  | "规定和决定授予国家的勋章和荣誉称号" | "规定和决定授予国家的荣誉称号和勋章" =>
    some ([.prescribeAward,.decideAward],[.nationalMedal,.nationalHonor])
  | "决定授予国家的勋章和荣誉称号" => some ([.decideAward],[.nationalMedal,.nationalHonor])
  | _ => none

private def agrees (i : Nat) (edit : Norm → Norm) : Option Bool := do
  let quote ← (numbered 1)[i]?
  let expected ← subjects[i]?
  let rs ← (lookup ⟨constitution.law, constitution.edition, ⟨67,0⟩, "1"⟩ constitution).decode some
  let [n] := rs.filter (·.quote == quote) | none
  let r := edit n
  guard (r.quote == quote && r.kind == .power && r.cond.isEmpty && r.scope.isEmpty &&
    r.exc.isEmpty && r.refs.isEmpty && r.amt.isEmpty && r.when.isEmpty)
  let who ← if r.who == "全国人民代表大会常务委员会" then some npcscOrgId
    else if r.who == "全国人民代表大会" then some npcOrgId else none
  let (verbs, objects) ← decode r.what
  let e : Evidence := ⟨.established,.established,.established,.established⟩
  return who == npcscOrgId && decide (objects.Perm expected) && expected.all fun s =>
    actions.all fun a => authority who a s e == .ofBool (verbs.contains a)

#guard [0,1,2,3].all fun i => agrees i id == some true
#guard agrees 3 (fun r => {r with what := "规定和决定授予国家的荣誉称号和勋章"}) == some true
#guard agrees 3 (fun r => {r with what := "决定授予国家的勋章和荣誉称号"}) == some false
#guard agrees 2 (fun r => {r with what := "决定驻外全权代表的任免"}) == some false
#guard agrees 0 (fun r => {r with who := "全国人民代表大会"}) == some false
#guard agrees 1 (fun r => {r with what := r.what.replace "重要协定" "协定"}) == none
#guard authority npcscOrgId .decideRatification .agreement {concludedWithForeignState := .established} == .undetermined
#guard authority npcscOrgId .decideRatification .treaty {concludedWithForeignState := .established} == .established
#guard authority npcscOrgId .prescribeSystem .otherSpecialRanks {} == .undetermined
#guard authority npcscOrgId .decideRemoval .representativeAbroad {} == .undetermined
private def findings := [FactStatus.established,.negated,.undetermined]
#guard findings.all fun foreignState => findings.all fun important =>
  let e : Evidence := {concludedWithForeignState := foreignState, importantAgreement := important}
  [Action.decideRatification,.decideAbrogation].all fun a =>
    authority npcscOrgId a .treaty e == foreignState &&
    authority npcscOrgId a .agreement e == foreignState.and important
#guard agrees 0 (fun r => {r with what := r.what.replace "全权" ""}) == none
#guard agrees 2 (fun r => {r with what := r.what.replace "专门" ""}) == none
end NormSemanticsPilot.CommitteeDistinctionsFixtures

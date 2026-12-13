import CnLawNormVerify.Comparison
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 2018年第67条第14至17项对应2004年第13至16项。此处建模作出决定、规定制度的职权，具体授勋或任命及事项分类另需证据。 -/
namespace CnLaw.Semantics.Constitution.CommitteeDistinctions
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

inductive Action where
  | decideAppointment | decideRemoval | decideRatification | decideAbrogation
  | prescribeSystem | prescribeAward | decideAward
  deriving DecidableEq, Repr

inductive Subject where
  | representativeAbroad | treaty | agreement | militaryRanks | diplomaticRanks | otherSpecialRanks
  | nationalMedal | nationalHonor
  deriving DecidableEq, Repr

/-- 各事实须指向同一拟议行为；仅核验该行为所需条件。协定是否重要由外部认定。 -/
structure Evidence where
  plenipotentiary : FactStatus := .undetermined
  concludedWithForeignState : FactStatus := .undetermined
  importantAgreement : FactStatus := .undetermined
  specialRankSystem : FactStatus := .undetermined

def authority (actor : OrgId) (action : Action) (subject : Subject) (e : Evidence) : FactStatus :=
  if actor != npcscOrgId then .negated else
  match subject, action with
  | .representativeAbroad, .decideAppointment | .representativeAbroad, .decideRemoval => e.plenipotentiary
  | .treaty, .decideRatification | .treaty, .decideAbrogation => e.concludedWithForeignState
  | .agreement, .decideRatification | .agreement, .decideAbrogation =>
    e.concludedWithForeignState.and e.importantAgreement
  | .militaryRanks, .prescribeSystem | .diplomaticRanks, .prescribeSystem => .established
  | .otherSpecialRanks, .prescribeSystem => e.specialRankSystem
  | .nationalMedal, .prescribeAward | .nationalMedal, .decideAward
  | .nationalHonor, .prescribeAward | .nationalHonor, .decideAward => .established
  | _, _ => .negated


/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteeDistinctions
open NormSemanticsPilot (lookup)


def committeeDistinctionsNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2004 edition_2018 : String) : List Bool :=
  let bodies := ["决定驻外全权代表的任免","决定同外国缔结的条约和重要协定的批准和废除",
    "规定军人和外交人员的衔级制度和其他专门衔级制度","规定和决定授予国家的勋章和荣誉称号"]
  let labels := ["（十三）","（十四）","（十五）","（十六）","（十七）"]
  let numbered (offset : Nat) := (labels.drop offset).zipWith (fun n t => n ++ t ++ "；") bodies
  let anchored (text : String) (offset : Nat) :=
    ((((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop (13 + offset)).take 4) == numbered offset
  let actions : List Action := [.decideAppointment,.decideRemoval,.decideRatification,
    .decideAbrogation,.prescribeSystem,.prescribeAward,.decideAward]
  let subjects : List (List Subject) := [[.representativeAbroad],[.treaty,.agreement],
    [.militaryRanks,.diplomaticRanks,.otherSpecialRanks],[.nationalMedal,.nationalHonor]]
  let decode (s : String) : Option (List Action × List Subject) :=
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
  let agrees (i : Nat) (edit : Norm → Norm) : Option Bool := do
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
  let findings := [FactStatus.established,.negated,.undetermined]
  [anchored edition_2004 0,
   anchored edition_2018 1,
   !anchored edition_2004 1,
   [0,1,2,3].all fun i => agrees i id == some true,
   agrees 3 (fun r => {r with what := "规定和决定授予国家的荣誉称号和勋章"}) == some true,
   agrees 3 (fun r => {r with what := "决定授予国家的勋章和荣誉称号"}) == some false,
   agrees 2 (fun r => {r with what := "决定驻外全权代表的任免"}) == some false,
   agrees 0 (fun r => {r with who := "全国人民代表大会"}) == some false,
   agrees 1 (fun r => {r with what := r.what.replace "重要协定" "协定"}) == none,
   authority npcscOrgId .decideRatification .agreement {concludedWithForeignState := .established} == .undetermined,
   authority npcscOrgId .decideRatification .treaty {concludedWithForeignState := .established} == .established,
   authority npcscOrgId .prescribeSystem .otherSpecialRanks {} == .undetermined,
   authority npcscOrgId .decideRemoval .representativeAbroad {} == .undetermined,
   findings.all fun foreignState => findings.all fun important => let e : Evidence := {concludedWithForeignState := foreignState, importantAgreement := important}
     [Action.decideRatification,.decideAbrogation].all fun a =>   authority npcscOrgId a .treaty e == foreignState &&   authority npcscOrgId a .agreement e == foreignState.and important,
   agrees 0 (fun r => {r with what := r.what.replace "全权" ""}) == none,
   agrees 2 (fun r => {r with what := r.what.replace "专门" ""}) == none]

end CnLaw.Semantics.Constitution.CommitteeDistinctions

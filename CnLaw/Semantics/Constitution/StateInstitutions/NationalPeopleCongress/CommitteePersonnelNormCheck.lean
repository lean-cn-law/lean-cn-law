-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteePersonnel

namespace NormSemanticsPilot.CommitteePersonnelFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteePersonnel

private def recess := "在全国人民代表大会闭会期间"
private def chairText := "根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选"
private def cabinetText := "根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选"
private def supervision := "根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员"
private def court := "根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长"
private def prosecution := "根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免"

private def labels := ["（九）","（十）","（十一）","（十二）","（十三）"]
private def texts := [recess ++ "，" ++ cabinetText,recess ++ "，" ++ chairText,supervision,court,prosecution]
private def groups : List (List Office) := [[.cabinet .minister,.cabinet .commissionDirector,.cabinet .auditorGeneral,.cabinet .secretaryGeneral],
  [.militaryOtherMember],[.supervisionDeputy,.supervisionMember],[.courtDeputy,.judge,.judicialCommittee,.militaryCourtHead],
  [.procuratorDeputy,.procurator,.procuratorialCommittee,.militaryProcuratorHead,.provincialProcuratorHead]]

private def passage (text : String) := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 9).take 5
private def numbered (xs : List String) := labels.zipWith (fun n body => n ++ body ++ "；") xs
#guard passage (include_str "../../../../../corpus/constitution-history/edition-2018.txt") == numbered texts
#guard passage (include_str "../../../../../corpus/constitution-history/edition-2004.txt") ==
  numbered ([recess ++ "，" ++ cabinetText,recess ++ "，" ++ chairText,court,prosecution,"决定驻外全权代表的任免"])
#guard route .amended2004 .supervisionDeputy == none
#guard ((route .amended2004 .judge).map Route.item, (route .amended2004 .procurator).map Route.item) ==
  (some 11,some 12)

private def decodeBasis (name : String) : Option Basis :=
  match name with
  | "国务院总理的提名" => some (.nomination .premier)
  | "中央军事委员会主席的提名" => some (.nomination .militaryChair)
  | "国家监察委员会主任的提请" => some (.submission .supervisionDirector)
  | "最高人民法院院长的提请" => some (.submission .courtPresident)
  | "最高人民检察院检察长的提请" => some (.submission .procuratorGeneral)
  | _ => none

-- Office names are reviewed in the context of their own clause; e.g. 委员
-- in item 11 denotes a member of the supervision commission.
private def officeNames (i : Nat) : List String :=
  match i with
  | 0 => ["部长","委员会主任","审计长","秘书长"]
  | 1 => ["中央军事委员会其他组成人员"]
  | 2 => ["国家监察委员会副主任","委员"]
  | 3 => ["最高人民法院副院长","审判员","审判委员会委员","军事法院院长"]
  | 4 => ["最高人民检察院副检察长","检察员","检察委员会委员","军事检察院检察长"]
  | _ => []

private def agrees (i : Nat) (edit : Norm → Norm) : Option Bool := do
  let quote ← (numbered texts)[i]?
  let offices ← groups[i]?
  let rs ← (lookup ⟨constitution.law, constitution.edition, ⟨67,0⟩, "1"⟩ constitution).decode some
  let [n] := rs.filter (·.quote == quote) | none
  let r := edit n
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
    route .amended2018 o == some ⟨i + 9, if provincial then .approveAppointmentOrRemoval else verb,
      if provincial then .provincialAppointmentOrRemoval else basis, hasRecess⟩ &&
    r.what.startsWith (recess ++ "，") == hasRecess

#guard [0,1,2,3,4].all fun i => agrees i id == some true
#guard agrees 0 (fun r => {r with what := r.what.replace "部长、委员会主任" "委员会主任、部长"}) == some true
#guard agrees 3 (fun r => {r with what := r.what.replace "审判员、" ""}) == some false
#guard agrees 0 (fun r => {r with what := r.what.replace "国务院总理" "中央军事委员会主席"}) == some false
#guard agrees 2 (fun r => {r with cond := [recess]}) == some false
#guard agrees 2 (fun r => {r with what := r.what.replace "任免" "决定"}) == some false
#guard agrees 3 (fun r => {r with what := r.what.replace "最高人民法院院长的提请" "提请"}) == none
#guard agrees 4 (fun r => {r with what := r.what.replace "并且批准" "并且任免"}) == none
#guard supported .amended2018 npcscOrgId .judge .appointOrRemove .negated
  (fun _ => .undetermined) == some .undetermined
#guard supported .amended2018 npcscOrgId (.cabinet .minister) .decideCandidate .negated
  (fun _ => .established) == some .negated
#guard supported .amended2018 npcscOrgId .supervisionMember .appointOrRemove .negated
  (fun _ => .established) == some .established
#guard supported .amended2018 npcscOrgId .provincialProcuratorHead .appointOrRemove .established
  (fun _ => .established) == some .negated
-- A submission for a different path supplies no evidence of the underlying
-- provincial appointment/removal. The clause does not specify personal qualifications.
#guard supported .amended2018 npcscOrgId .provincialProcuratorHead .approveAppointmentOrRemoval .negated
  (fun b => if b == .submission .procuratorGeneral then .established else .undetermined) == some .undetermined
#guard supported .amended2018 npcscOrgId .provincialProcuratorHead .approveAppointmentOrRemoval .negated
  (fun b => if b == .provincialAppointmentOrRemoval then .established else .undetermined) == some .established
end NormSemanticsPilot.CommitteePersonnelFixtures

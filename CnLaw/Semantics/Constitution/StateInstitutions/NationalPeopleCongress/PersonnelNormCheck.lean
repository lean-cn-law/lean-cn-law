-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel

/-! Reviewed 2018 personnel clauses. Item labels in the source quotation identify the
record independently of generated list order. Decode the extracted fields separately. -/
namespace NormSemanticsPilot.PersonnelFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.Personnel

private def actorId : String → Option OrgId
  | "全国人民代表大会" => some npcOrgId
  | "全国人民代表大会常务委员会" => some npcscOrgId
  | _ => none

private def nominator : String → Option Nominator
  | "中华人民共和国主席" => some .president
  | "国务院总理" => some .premier
  | "中央军事委员会主席" => some .militaryChair
  | _ => none

private def readOffice : String → Option Office
  | "中华人民共和国主席" => some .president
  | "副主席" => some .vicePresident
  | "国务院总理" => some .premier
  | "国务院副总理" | "副总理" => some .vicePremier
  | "国务委员" => some .stateCouncillor
  | "各部部长" => some .minister
  | "各委员会主任" => some .commissionDirector
  | "审计长" => some .auditorGeneral
  | "秘书长" => some .secretaryGeneral
  | "中央军事委员会主席" => some .militaryChair
  | "中央军事委员会其他组成人员" => some .militaryMember
  | "国家监察委员会主任" => some .supervisionDirector
  | "最高人民法院院长" => some .courtPresident
  | "最高人民检察院检察长" => some .procuratorGeneral
  | _ => none

private def officeList (actor : OrgId) (action : Action) (who : Option Nominator)
    (text : String) : Option (List Power) := do
  -- Prefer a complete office name (including the 和 in 中华人民共和国).
  -- Interpret a conjunction only if each member is itself a recognized office.
  let groups ← (text.splitOn "、").mapM fun name => do
    if let some office := readOffice name then return [office]
    (name.splitOn "和").mapM readOffice
  let offices := groups.flatten
  return offices.map (fun office => ⟨actor, action, office, who⟩)

private def clause (actor : OrgId) (s : String) : Option (List Power) := do
  if let some offices := s.dropPrefix? "选举" then return ← officeList actor .elect none offices.toString
  if let some offices := s.dropPrefix? "罢免" then return ← officeList actor .remove none offices.toString
  let some rest := s.dropPrefix? "根据" | none
  let [who, object] := rest.toString.splitOn "的提名，决定" | none
  let some offices := object.dropSuffix? "的人选" | none
  officeList actor .decideNominee (some (← nominator who)) offices.toString

private def powers (label : String) (rules : List Norm) : Option (List Power) := do
  let [r] := rules.filter (fun r => r.quote.startsWith label) | none
  guard (r.kind == .power && r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let actor ← actorId r.who
  return (← (r.what.splitOn "；").mapM (clause actor)).flatten

private def project (label : String) (office : Office) (rules : List Norm) : Option Power := do
  let [p] := (← powers label rules).filter (fun p => decide (p.office = office)) | none
  return p

private def source (article : Nat) :=
  lookup ⟨constitution.law, constitution.edition, ⟨article, 0⟩, "1"⟩ constitution

-- The complete lists are checked, so losing or adding any office changes the result.
private def families : List (String × String × List Office) :=
  [("（四）", "（一）", [.president, .vicePresident]),
   ("（五）", "（二）", [.premier, .vicePremier, .stateCouncillor, .minister,
     .commissionDirector, .auditorGeneral, .secretaryGeneral]),
   ("（六）", "（三）", [.militaryChair, .militaryMember]),
   ("（七）", "（四）", [.supervisionDirector]),
   ("（八）", "（五）", [.courtPresident]),
   ("（九）", "（六）", [.procuratorGeneral])]

#guard families.all fun (pick, dismiss, offices) =>
  (source 62).agreesWith (powers pick) (offices.map selection) == some true &&
  (source 63).agreesWith (powers dismiss) (offices.map removal) == some true

#guard (source 62).agreesWith (project "（五）" .premier) (selection .premier) = some true ∧
    (source 62).agreesWith (project "（七）" .supervisionDirector) (selection .supervisionDirector) = some true ∧
    (source 63).agreesWith (project "（二）" .premier) (removal .premier) = some true ∧
    (source 63).agreesWith (project "（四）" .supervisionDirector) (removal .supervisionDirector) = some true

#guard (source 62).agreesWith (project "（五）" .premier)
    {selection .premier with nomination := some .premier} = some false ∧
    (source 62).agreesWith (project "（五）" .premier) {selection .premier with action := .elect} = some false ∧
    (source 63).agreesWith (project "（四）" .supervisionDirector)
      {removal .supervisionDirector with actor := npcscOrgId} = some false ∧
    (source 62).agreesWith (project "（七）" .premier) (selection .premier) = none

-- Item 5 retains the nomination inside what. Its separate condition list is empty.
#guard (source 62).decode (fun rules => do
  let [r] := rules.filter (fun r => r.quote.startsWith "（五）") | none
  return r.cond) = some []

-- Change only the data under test. The common verifier must follow the new
-- nominator and refuse an unqualified decision when the nomination is omitted.
private def withDecisionText (text : String) (rules : List Norm) :=
  rules.map (fun r => if r.quote.startsWith "（五）" then { r with what := text } else r)

#guard (source 62).decode (fun rs => project "（五）" .premier
    (withDecisionText "根据国务院总理的提名，决定国务院总理的人选" rs)) =
      some {selection .premier with nomination := some .premier}
#guard (source 62).decode (fun rs => project "（五）" .premier
    (withDecisionText "决定国务院总理的人选" rs)) = none

private def changedPremierAgrees (edit : Norm → Norm) : Option Bool := do
  let actual ← (source 62).decode fun rules => project "（五）" .premier
    (rules.map fun r => if r.quote.startsWith "（五）" then edit r else r)
  return decide (actual = selection .premier)

#guard changedPremierAgrees id = some true
#guard changedPremierAgrees (fun r => {r with cond := ["新增前提"]}) = none
#guard changedPremierAgrees (fun r => {r with exc := ["新增例外"]}) = none
#guard changedPremierAgrees (fun r => {r with scope := "新增范围"}) = none

private def wrongEdition := lookup ⟨constitution.law, "2004-03-14", ⟨62, 0⟩, "1"⟩ constitution
example : wrongEdition = .unavailableEdition := rfl
example : wrongEdition.agreesWith (project "（五）" .premier) (selection .premier) = none := rfl

example : (selection .premier).nominationEvidence (fun _ => .undetermined) = .undetermined := rfl

#guard (source 62).decode (fun rs => powers "（五）"
    (withDecisionText "根据中华人民共和国主席的提名，决定国务院总理的人选；未解析的另一项职权" rs)) = none
#guard (source 63).decode (powers "（七）") = none

-- Independent source channel: use article boundaries and the item label to
-- read each edition's actual line from the digest-checked corpus.
private def seventh (text : String) : Option String := do
  let [_, rest] := text.splitOn "第六十二条" | none
  let [body, _] := rest.splitOn "第六十三条" | none
  let [line] := (body.splitOn "\n").filter (·.startsWith "（七）") | none
  return line

private def oldLine := seventh (include_str "../../../../../corpus/constitution-history/edition-2004.txt")
private def currentLine := seventh (include_str "../../../../../corpus/constitution-history/edition-2018.txt")

private def quoteTrial (replacement : Option String) : Option (Bool × Bool) := do
  let expected ← currentLine
  let rules ← (source 62).decode some
  let updated := rules.map fun r =>
    if r.quote.startsWith "（七）" then {r with quote := replacement.getD r.quote} else r
  let [r] := updated.filter (fun n => n.quote.startsWith "（七）") | none
  let p ← project "（七）" .supervisionDirector updated
  return (decide (p = selection .supervisionDirector), r.quote == expected)

#guard oldLine = some "（七）选举最高人民法院院长；"
#guard currentLine = some "（七）选举国家监察委员会主任；"
#guard quoteTrial none = some (true, true)
#guard quoteTrial oldLine = some (true, false)

end NormSemanticsPilot.PersonnelFixtures

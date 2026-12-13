import CnLawNormVerify.Pilot
import CnLaw.Semantics.Constitutional.Constitution.Personnel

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
  | _ => none

private def officeName : Office → String
  | .premier => "国务院总理"
  | .supervisionDirector => "国家监察委员会主任"

private def clause (actor : OrgId) (office : Office) (s : String) : Option Power := do
  let target := officeName office
  if s == "选举" ++ target then return ⟨actor, .elect, office, none⟩
  if let some offices := s.dropPrefix? "罢免" then
    guard ((offices.toString.splitOn "、").contains target)
    return ⟨actor, .remove, office, none⟩
  let some rest := s.dropPrefix? "根据" | none
  let [who, object] := rest.toString.splitOn "的提名，决定" | none
  guard (object == target ++ "的人选")
  return ⟨actor, .decideNominee, office, some (← nominator who)⟩

private def project (label : String) (office : Office) (rules : List Norm) : Option Power := do
  let [r] := rules.filter (fun r => r.quote.startsWith label) | none
  guard (r.kind == .power)
  let actor ← actorId r.who
  let [p] := (r.what.splitOn "；").filterMap (clause actor office) | none
  return p

private def source (article : Nat) :=
  lookup ⟨constitution.law, constitution.edition, ⟨article, 0⟩, "1"⟩ constitution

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

example : (selection .premier).nominationEvidence (fun _ => .undetermined) = .undetermined := rfl

end NormSemanticsPilot.PersonnelFixtures

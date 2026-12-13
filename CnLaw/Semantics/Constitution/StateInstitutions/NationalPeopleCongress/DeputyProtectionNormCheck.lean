-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.DeputyProtection

namespace NormSemanticsPilot.DeputyProtectionFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.DeputyProtection

private def src := lookup ⟨constitution.law, constitution.edition, ⟨74, 0⟩, "1"⟩ constitution
private def sitting := "经全国人民代表大会会议主席团许可（开会期间）"
private def recess := "经全国人民代表大会常务委员会许可（闭会期间）"
private def statuses := [FactStatus.established, .negated, .undetermined]

-- The extracted conditions are positive permission phrases. The negative
-- polarity attaching them to the immunity is recoverable from the quotation.
private def line := "全国人民代表大会代表，非经全国人民代表大会会议主席团许可，在全国人民代表大会闭会期间非经全国人民代表大会常务委员会许可，不受逮捕或者刑事审判。"
#guard (include_str "../../../../../corpus/constitution-history/edition-2018.txt").splitOn "\n"
  |>.contains ("第七十四条　" ++ line)

private def authority (session : Session) (conditions : List String) : Option Bool := do
  let tags ← conditions.mapM fun s =>
    if s == sitting then some (Session.sitting, true)
    else if s == recess then some (.recess, false)
    else if s == "经全国人民代表大会会议主席团许可（闭会期间）" then some (.recess, true)
    else none
  guard (tags.length == 2)
  let [(_, presidium)] := tags.filter (·.1 == session) | none
  return presidium

private def agrees (edit : Norm → Norm)
    (model : Session → FactStatus → FactStatus → FactStatus := protectionApplies) : Option Bool := src.decode fun rs => do
  let [original] := rs | none
  let r := edit original
  guard (r.who == "全国人民代表大会代表" && r.kind == .exemption &&
    r.what == "不受逮捕或者刑事审判" && r.quote == line && r.exc.isEmpty &&
    r.amt.isEmpty && r.scope.isEmpty && r.refs.isEmpty && r.when.isEmpty)
  let results ← [Session.sitting, .recess].mapM fun session => do
    let presidium ← authority session r.cond
    return statuses.all fun p => statuses.all fun c =>
      (if presidium then p else c).not == model session p c
  return results.all id

#guard agrees id == some true
-- Equivalent reading: neither applicable permission route is established.
-- A phase mismatch disables that route, even if the other body gave permission.
private def neitherRoute (session : Session) (p c : FactStatus) : FactStatus :=
  let sittingRoute := (FactStatus.ofBool (session == .sitting)).and p
  let recessRoute := (FactStatus.ofBool (session == .recess)).and c
  sittingRoute.not.and recessRoute.not

#guard agrees id neitherRoute == some true
-- Incorrect scope: either body's permission defeats the protection in both phases.
#guard agrees id (fun _ p c => (p.or c).not) == some false
-- Incorrect polarity: treat the positive permission fields as the immunity trigger.
#guard agrees id (fun session p c => if session == .sitting then p else c) == some false
#guard agrees (fun r => {r with cond := r.cond.reverse}) == some true
#guard agrees (fun r => {r with cond := r.cond.map (·.replace recess "经全国人民代表大会会议主席团许可（闭会期间）")}) == some false
#guard agrees (fun r => {r with cond := r.cond.take 1}) == none
#guard agrees (fun r => {r with quote := ""}) == none
#guard protectionApplies .sitting .undetermined .established == .undetermined
#guard protectionApplies .recess .established .negated == .established

end NormSemanticsPilot.DeputyProtectionFixtures

import CnLawNormVerify.Comparison
import CnLaw.Kernel.Organization

/-! 2018年修正宪法第74条。代表身份及逮捕或刑事审判事实由调用方核定；此处只判断本条所规定的保障。 法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.DeputyProtection

open CnLaw.Organization

/-! ## 形式化模型 -/

inductive Session where
  | sitting | recess
  deriving DecidableEq, Repr

/-- 许可证据须针对本次措施及该名代表。 -/
def protectionApplies (session : Session) (presidium standingCommittee : FactStatus) : FactStatus :=
  match session with
  | .sitting => presidium.not
  | .recess => standingCommittee.not


/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.DeputyProtection
open NormSemanticsPilot (lookup)
-- The extracted conditions are positive permission phrases. The negative
-- polarity attaching them to the immunity is recoverable from the quotation.
-- Equivalent reading: neither applicable permission route is established.
-- A phase mismatch disables that route, even if the other body gave permission.
-- Incorrect scope: either body's permission defeats the protection in both phases.
-- Incorrect polarity: treat the positive permission fields as the immunity trigger.

def deputyProtectionNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 : String) : List Bool :=
  let src := lookup ⟨constitution.law, constitution.edition, ⟨74, 0⟩, "1"⟩ constitution
  let sitting := "经全国人民代表大会会议主席团许可（开会期间）"
  let recess := "经全国人民代表大会常务委员会许可（闭会期间）"
  let statuses := [FactStatus.established, .negated, .undetermined]
  let line := "全国人民代表大会代表，非经全国人民代表大会会议主席团许可，在全国人民代表大会闭会期间非经全国人民代表大会常务委员会许可，不受逮捕或者刑事审判。"
  let authority (session : Session) (conditions : List String) : Option Bool := do
    let tags ← conditions.mapM fun s =>
      if s == sitting then some (Session.sitting, true)
      else if s == recess then some (.recess, false)
      else if s == "经全国人民代表大会会议主席团许可（闭会期间）" then some (.recess, true)
      else none
    guard (tags.length == 2)
    let [(_, presidium)] := tags.filter (·.1 == session) | none
    return presidium
  let agrees (edit : Norm → Norm)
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
  let neitherRoute (session : Session) (p c : FactStatus) : FactStatus :=
    let sittingRoute := (FactStatus.ofBool (session == .sitting)).and p
    let recessRoute := (FactStatus.ofBool (session == .recess)).and c
    sittingRoute.not.and recessRoute.not
  [edition_2018.splitOn "\n" |>.contains ("第七十四条　" ++ line),
   agrees id == some true,
   agrees id neitherRoute == some true,
   agrees id (fun _ p c => (p.or c).not) == some false,
   agrees id (fun session p c => if session == .sitting then p else c) == some false,
   agrees (fun r => {r with cond := r.cond.reverse}) == some true,
   agrees (fun r => {r with cond := r.cond.map (·.replace recess "经全国人民代表大会会议主席团许可（闭会期间）")}) == some false,
   agrees (fun r => {r with cond := r.cond.take 1}) == none,
   agrees (fun r => {r with quote := ""}) == none,
   protectionApplies .sitting .undetermined .established == .undetermined,
   protectionApplies .recess .established .negated == .established]

end CnLaw.Semantics.Constitution.DeputyProtection

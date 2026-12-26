import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.PowerVocabulary
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»

/-! 第六十二条逐项读取正式句树的语义输入及其分句层级。 -/

namespace CnLaw.Semantics.Constitution.StateInstitution

open CnLaw CnLaw.Syntax

@[legal_auxiliary "Project the action and detail types from the existing numbered authority."]
private def legacyOperandTypes {Action Detail Open : Type}
    (_ : Edition → Option (LegalModel (NumberedAuthority NKind Action Detail Open))) :
    Type × Type := (Action, Detail)

@[legal_auxiliary "Use the action type of the formal numbered authority."]
private abbrev PowerAction := (legacyOperandTypes powers.modelAt).1

@[legal_auxiliary "Use the detail type of the formal numbered authority."]
private abbrev PowerDetail := (legacyOperandTypes powers.modelAt).2

@[deprecated "Use the action type of powers.modelAt." (since := "2026-12-21")]
abbrev CongressActions := PowerAction

@[deprecated "Use the detail type of powers.modelAt." (since := "2026-12-21")]
abbrev CongressDetails := PowerDetail

end CnLaw.Semantics.Constitution.StateInstitution

namespace CnLaw.Semantics.Constitution.CongressPowerSelection

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.CongressStatus (highest standing)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.GeneralPrinciple (divisionOutline establishSpecialRegion powerOrgans)
open CnLaw.Semantics.Constitution.StateInstitution (PowerAction PowerDetail)

-- Legacy result types are projections of the native source bindings, not
-- another grammar reader. The article owns only one structural model.
private abbrev ItemTree := RoseTree (SelectedNode SourcePayloadBinding)

private def payloads (tree : ItemTree) : List SourcePayloadBinding :=
  tree.values.filterMap (·.binding)

private def identities (tree : ItemTree) : List ObjectId :=
  (payloads tree).filterMap (·.identity)

@[legal_auxiliary "区分同一条的立法、人事和明列事项的动作"]
private inductive GoverningAction where
  | legislation (action : LegislativePowers.Function)
  | personnel (action : Personnel.Action)
  | listed (action : ListedPowers.Action)

@[legal_auxiliary "按句法分句保持行为、对象与条件的共同作用域"]
private inductive ItemEffect where
  | constitutional (action : LegislativePowers.Function)
  | basicLaw (routes : List (LegislativePowers.Function × LegislativePowers.BasicLawClass))
  | personnel (routes : List Personnel.Power)
  | listed (routes : List (ListedPowers.Action × ListedPowers.Subject))
      (check : Option (FactStatus → FactStatus))
  | residual (basis : ListedPowers.ResidualPowerBasis)

private def actionKind (action : ObjectId) : Option GoverningAction :=
  (LegislativePowers.Function.ofObjectId action).map .legislation <|>
  (Personnel.Action.ofObjectId action).map .personnel <|>
  (ListedPowers.Action.ofObjectId action).map .listed

/-- The selected source frame owns the office, not its textual position.
The deprecated office enum only validates the expected owner identity. -/
private def personnelClause (actor : ObjectId) (action : Personnel.Action)
    (clause : GovernedClause PowerAction PowerDetail)
    (frame : SourcePredicateFrame) (target : SourceArgumentBinding) : Option ItemEffect := do
  let nominations := frame.arguments.filter (·.role == .advmod)
  let nomination : Option Personnel.Nominator ← match action, nominations with
    | .elect, [] => some none
    | .decideNominee, [qualification] => do
      let [nominal] := qualification.nominalFrames | none
      guard (nominal.headBinding.value == ⟨"cn.constitution.art62.nomination"⟩)
      let [entry] := nominal.qualifications.filter (fun edge =>
        edge.governed == nominal.headBinding && edge.role == .nmod) | none
      let role ← Personnel.Nominator.ofObjectId entry.modifier.value
      pure (some role)
    | _, _ => none
  let nodes := target.nominalFrames
  let edges := nodes.flatMap (·.qualifications)
  let candidates := (nodes.map (·.headBinding) ++ edges.map (·.modifier)).eraseDups
  let offices ← (candidates.filterMap fun node =>
    (Personnel.Office.ofObjectId node.value).map (node, ·)).mapM fun (node, office) => do
      let [owner] := edges.filter (fun edge =>
        edge.governed == node && edge.role == .nmod) | none
      guard (owner.modifier.value == Personnel.officeBody office)
      return office
  let selected := (identities clause.target).filterMap Personnel.Office.ofObjectId
  guard (!offices.isEmpty && offices.length == selected.length &&
    selected.all offices.contains && offices.eraseDups.length == offices.length)
  return .personnel (selected.map fun office => ⟨actor, action, office, nomination⟩)

/-- Project each actual governed predicate and its marked object. -/
private def clauseEffect (actor : ObjectId)
    (clause : GovernedClause PowerAction PowerDetail) : Option ItemEffect := do
  let first :: rest := clause.sourceFrames | none
  guard (clause.sourceFrames.mapM (·.predicate) == some clause.actions)
  let target ← first.argumentAt? .obj
  guard (rest.all fun frame => frame.argumentAt? .obj == some target)
  let .nominal members := target.value | none
  let ids := members.filterMap (·.value)
  let edges := target.nominalFrames.flatMap (·.qualifications)
  let qualifiers := edges.map (·.modifier.value)
  match ← clause.actions.mapM actionKind with
  | [.personnel action] => personnelClause actor action clause first target
  | [.legislation action] =>
    guard ([.amendConstitution, .superviseImplementation].contains action)
    guard ((ids ++ qualifiers).contains constitutionalSupremacy.constitution)
    return .constitutional action
  | .legislation first :: rest =>
    let kinds ← (first :: (← rest.mapM fun act => match act with
      | .legislation action => some action
      | _ => none)).mapM fun action =>
        if [.enactBasicLaw, .amendBasicLaw].contains action then some action else none
    let classes := qualifiers.filterMap LegislativePowers.BasicLawClass.ofObjectId
    guard (!classes.isEmpty && kinds.eraseDups.length == kinds.length &&
      classes.eraseDups.length == classes.length)
    return .basicLaw (classes.flatMap fun category => kinds.map (·, category))
  | .listed first :: rest =>
    let next ← rest.mapM fun act => match act with
      | .listed action => some action
      | _ => none
    let subjects := ids.flatMap fun id =>
      if id == ⟨"cn.constitution.art62.divisionEstablishment"⟩ then
        (edges.filter (fun edge => edge.governed.value == id && edge.role == .nmod)).filterMap
          (ListedPowers.Subject.ofObjectId ∘ (·.modifier.value))
      else (ListedPowers.Subject.ofObjectId id).toList
    let check : Option (FactStatus → FactStatus) ← if subjects == [.standingCommitteeDecision] then do
      let [modifier] := edges.filter (fun edge => edge.role == .amod &&
        edge.governed.value == ⟨"cn.subject.standingCommitteeDecision"⟩) | none
      guard (modifier.modifier.value == ⟨"cn.qualifier.inappropriate"⟩)
      let [decision] := target.nominalFrames | none
      let [maker] := decision.directQualifications.filter (·.role == .nmod) | none
      guard (maker.modifier.referent.getD (.object maker.modifier.value) == standing.committee)
      pure (some (id : FactStatus → FactStatus))
    else do
      guard (!subjects.contains .standingCommitteeDecision)
      pure none
    guard (!subjects.isEmpty && subjects.eraseDups.length == subjects.length)
    let sarSubjects := subjects.filter (fun subject => [.sarEstablishment, .sarSystem].contains subject)
    unless sarSubjects.isEmpty do
      let sar := ObjectRef.category divisionOutline.system establishSpecialRegion.region
      guard (sarSubjects.all fun subject => target.nominalFrames.any fun nominal =>
        ListedPowers.Subject.ofObjectId nominal.head == some subject &&
          nominal.attachments.any fun edge =>
            edge.governed == nominal.headBinding && edge.role == .nmod &&
              match edge.facet with
              | .bound binding => binding.referent == some sar
              | .predication _ => false)
    return .listed (subjects.flatMap fun subject => (first :: next).map (·, subject)) check
  | _ => none

@[legal_auxiliary "保留每个法律项，不把项内分句合并为一个条件域"]
private def itemEffect (actor : CnLaw.Objects.ObjectId) (exercise : ObjectId) :
    GovernedItem PowerAction PowerDetail ObjectId → Option ItemEffect
  | .openClause basis context => do
    let basis ← ListedPowers.ResidualPowerBasis.ofObjectId basis
    let bound := identities context
    guard ([highest.rank, highest.power, highest.category, exercise].all bound.contains &&
      highest.holds (.organization actor))
    return .residual basis
  | .governed clauses => do
    let effects ← clauses.mapM (clauseEffect actor)
    match effects with
    | [one] => return one
    | first :: rest =>
      let routes ← (first :: rest).mapM fun effect => match effect with
        | .personnel routes => some routes
        | _ => none
      return .personnel routes.flatten
    | [] => none

private abbrev PowerModel :=
  CnLaw.Objects.ObjectId × NKind × LegislativePowers.Function × LegislativePowers.Function ×
      List (LegislativePowers.Function × LegislativePowers.BasicLawClass) ×
      List (List Personnel.Power) × List (List (ListedPowers.Action × ListedPowers.Subject)) ×
      ListedPowers.ResidualPowerBasis ×
      (CnLaw.Objects.ObjectId → ListedPowers.Action → ListedPowers.Subject → FactStatus → FactStatus)

/-- 从每版真实编号项和统领句导出兼容查询。 -/
@[legal_auxiliary "依直接支配关系生成权能，不断言实际行权",
  deprecated "Read the numbered authority from powers.modelAt." (since := "2026-12-20")]
def derive (scope : NumberedAuthority NKind PowerAction PowerDetail ObjectId) :
    Option PowerModel := do
  let ⟨identity, exercise, mode, items⟩ := scope
  guard (identity == powerOrgans.npcInstitution && mode == .power)
  let effects ← items.mapM (itemEffect identity exercise ∘ Prod.snd)
  let constitutional : List LegislativePowers.Function := effects.filterMap fun effect => match effect with
    | .constitutional action => some action
    | _ => none
  let [amendment, oversight] := constitutional | none
  guard (amendment == .amendConstitution && oversight == .superviseImplementation)
  let [legislation] := effects.filterMap (fun effect => match effect with
    | .basicLaw routes => some routes
    | _ => none) | none
  let selection := effects.filterMap (fun effect => match effect with
    | .personnel routes => some routes
    | _ => none)
  let listed := effects.filterMap (fun effect => match effect with
    | .listed routes check => some (routes, check)
    | _ => none)
  let [residual] := effects.filterMap (fun effect => match effect with
    | .residual basis => some basis
    | _ => none) | none
  let query := fun requester action target evidence =>
    if requester != identity then .negated
    else match listed.find? (fun (routes, _) => routes.contains (action, target)) with
      | some (_, check) => check.elim .established (· evidence)
      | none => .negated
  return (identity, mode, amendment, oversight, legislation,
    selection, listed.map Prod.fst, residual, query)

end CnLaw.Semantics.Constitution.CongressPowerSelection

import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Kernel.Metadata.Declarations
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.PowerVocabulary
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.EditionRegistry
import CnLaw.Semantics.Shared.OpenEnumeration
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Generated.Corpus.Constitution
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Kernel.Syntax.Tree.Threshold

/-!
# 全国人大其他明列及开放职权（第62条第10—16项）

2018年文本：计划预算、改变或撤销不适当决定、区划及特别行政区、战争和平与其他职权。
开放职权的实际依据须外部核对，不由条文兜底自动产生权限。

## 明列职权和剩余事项
第62条第10、11项审查及批准计划、预算和执行报告；第12项改变或者撤销常委会不适当决定；
第13、14项批准省级单位建置及决定特别行政区设立制度，第15项决定战争和平问题。
行为与事项的对应关系为封闭明列，不把“其他职权”混入上述集合。
第16项的额外权力属于应由最高国家权力机关行使的其他职权，具体事项仍须有相应依据；空证据返回待定而非授权。
实际计划预算内容、决定不适当的认定、特别行政区制度及决议是否生效不由本模型作出。
-/

namespace CnLaw.Semantics.Constitution.ListedPowers

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第62条第10—15项：明列职权及行为对象 -/

open CnLaw.Syntax CnLaw.Objects
open CnLaw.Syntax.Static GeneralPrinciple StateInstitution

private def decisionScope {db : Registry Edition} {key} {s : Selected db key}
    (arg : Cursor s) : Option Bool := do
  let holder ← arg.role .nmod
  let head ← arg.nominalHead.toOption
  let qualifier ← (← head.parent?).role .amod
  let owner := (← (query s `powers.committee).toOption).cursor
  let unsuitable := (← (query s `powers.impropriety).toOption).cursor
  guard (holder.node.start ≤ owner.id && owner.id ≤ holder.id)
  guard (qualifier.node.start ≤ unsuitable.id && unsuitable.id ≤ qualifier.id)
  let peer ← (owner.resolve `CongressStatus.standing.npcscTerm).toOption
  return peer.targetKey == CongressStatus.article57.key `standing &&
    unsuitable.identity == some ⟨"cn.qualifier.inappropriate"⟩

private def subjects {db : Registry Edition} {key} {s : Selected db key}
    (arg : Cursor s) : Option (List Subject) := do
  let heads := fun (nodes : List (Cursor s)) => nodes.mapM fun c => do
    Subject.ofObjectId (← (← c.nominalHead.toOption).identity)
  if let some group := arg.projectedGroup then return ← heads group.members
  if let some target := arg.identity.bind Subject.ofObjectId then return [target]
  let group ← (← arg.role .nmod).projectedGroup
  heads group.members

-- The legacy enum decoder projects the actual shared exercise group.
-- Preserve its common argument and printed order; do not store a second
-- authority model with independent condition or qualification flags.
private def listedGroup {db : Registry Edition} {key} {s : Selected db key}
    (power : PowerItem s) : Option (List (Subject × List (Action × Exercise s))) := do
  let exercises ← (power.exercisesMatching Action.ofObjectId).toOption
  let some (_,first) := exercises.head? | return []
  let [target] := first.arguments | none
  guard (exercises.all fun (_,exercise) => exercise.arguments.map (·.id) == [target.id])
  return (← subjects target).map fun subject => (subject,exercises)

private structure ItemSource where
  db : Registry Edition
  selected : Selected db (article62.key `powers)
  items : Cursor selected

private def itemSource (edition : Edition) : Option ItemSource := do
  let db ← ((CnLaw.Syntax.Static.Corpus.registryFor CnLaw.Generated.Corpus.Constitution.archive CnLaw.Semantics.Constitution.articlePreparedWindows.referenceFor?) [article1,article2,CongressStatus.article57,article62]).toOption
  let s ← (db.atEdition (article62.key `powers) edition).toOption
  let list := (← (query s `powers.items).toOption).cursor
  return ⟨db, s, list⟩

private def listedGroups (source : ItemSource) :
    Option (List (List (Subject × List (Action × Exercise source.selected)))) := do
  let members ← source.items.governedPowers.toOption
  let groups ← members.mapM listedGroup
  return groups.filter (!·.isEmpty)

private def pairsOfListedGroup {db : Registry Edition} {key} {s : Selected db key}
    (rows : List (Subject × List (Action × Exercise s))) : List (Action × Subject) :=
  rows.flatMap fun (subject,exercises) => exercises.map fun (action,_) => (action,subject)

/-- The independent source review uses the very same selected exercise
projection as the deprecated finite query. It does not parse the text. -/
@[legal_auxiliary "Project one selected source member for an independent comparison"]
def listedPairsForItem {db : Registry Edition} {key} {s : Selected db key}
    (power : PowerItem s) : Option (List (Action × Subject)) :=
  (listedGroup power).map pairsOfListedGroup

@[legal_auxiliary "Project the numbered action and object pairs from one edition"]
def listedItemRoutesFor (edition : Edition) : Option (List (List (Action × Subject))) := do
  let groups ← listedGroups (← itemSource edition)
  return groups.map pairsOfListedGroup

@[legal_auxiliary "Check the residual scope against the standing classification in the same edition"]
def residualScope (edition : Edition) : Option (ObjectId × ResidualPowerBasis) := do
  let source ← itemSource edition
  let s := source.selected
  let h ← (source.db.atEdition (CongressStatus.article57.key `highest) edition).toOption
  let list := source.items
  let item ← (← list.governedPowers.toOption).getLast?
  let actor ← (← item.subject).objectId.toOption
  guard ((← (query h `highest.classification).toOption).cursor.modality == some .definition)
  guard ((← (query h `highest.congress).toOption).cursor.objectReference.toOption == some (.object actor))
  let inside := fun name => do
    let hit ← (query s name).toOption
    guard (item.item.node.start ≤ hit.id && hit.id < item.item.id)
    return hit.cursor
  for (fromName,toName) in [(`powers.residualRank,`highest.rank),
      (`powers.residualPowerDomain,`highest.power),(`powers.residualAuthorityKind,`highest.category)] do
    let a ← (← inside fromName).identity
    let b ← (← (query h toName).toOption).cursor.identity
    guard (a == b)
  let verb ← ((← inside `powers.exerciseResidual).resolve `powers.exerciseAuthorityTerm).toOption
  guard (verb.targetKey == article62.key `powers && verb.origin.id == (← (query s `powers.exerciseListed).toOption).id)
  guard ((← inside `powers.residualExtent).binding.any (·.meaning == some (.enumerationExtent .nonExhaustive)))
  let basis ← ResidualPowerBasis.ofObjectId (← (← inside `powers.residual).identity)
  return (actor,basis)

-- The retired observation interface supplies only the impropriety of the
-- actual selected decision. All other required observations remain unknown.
-- Use the common exercise evaluator before accepting that limited input.
private def legacyObservation {db : Registry Edition} {key} {s : Selected db key}
    (subject : Subject) (exercise : Exercise s) : FactStatus → FactStatus :=
  let applicability := exercise.evaluate .established fun node =>
    if exercise.power.subject.any (·.id == node.id) then .established else .undetermined
  if applicability.toOption != some .established then fun _ => .undetermined
  else if subject != .standingCommitteeDecision then fun _ => .established
  else
    let qualified := match exercise.arguments with
      | [target] => (decisionScope target).getD false
      | _ => false
    if qualified then id else fun _ => .undetermined

-- A compact, transient compatibility dispatch table is generated from the
-- selected exercises, not stored as a separate legal relation or per-edition
-- model. No case observation is admitted without the checked source geometry.
private def listedQueryFor (edition : Edition) :
    Option (OrgId → Action → Subject → FactStatus → FactStatus) := do
  let source ← itemSource edition
  let list := source.items
  let holder ← (← (← (← list.parent?).parent?).role .nsubj).objectId.toOption
  let groups ← listedGroups source
  let routes := groups.flatten.flatMap fun (subject,exercises) =>
    exercises.map fun (action,exercise) => ((action,subject),legacyObservation subject exercise)
  return fun actor action subject impropriety =>
    if actor != holder then .negated else
      match (routes.filter (fun entry => entry.1 == (action,subject))).map Prod.snd with
      | [] => .negated
      | [observe] => observe impropriety
      | _ => .undetermined

@[legal_model] def listedPower :
    (actor : OrgId) → (action : Action) → (subject : Subject) →
      (impropriety : FactStatus) → FactStatus :=
  (listedQueryFor .amended2018).getD (fun _ _ _ _ => .undetermined)

@[deprecated listedPower (since := "2026-12-20"), legal_auxiliary "旧查询入口转发到正式条文派生模型"]
abbrev listed :
    (actor : OrgId) → (action : Action) → (subject : Subject) →
      (impropriety : FactStatus) → FactStatus := listedPower


@[legal_model] def listedFunctionsModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 62 "1.10" "（十）审查和批准国民经济和社会发展计划和计划执行情况的报告；"), methods := [.literal]
      conclusion := "计划预算审查批准、常委会不适当决定的改变撤销、行政区建置及特别行政区制度、战争和平决定分列。"
      scopeNote := "各项行为与对象分别核对；不适当为外部认定。"
      supporting := [⟨(constitutionFamily.source .amended2018 62 "1.11" "（十一）审查和批准国家的预算和预算执行情况的报告；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.12" "（十二）改变或者撤销全国人民代表大会常务委员会不适当的决定；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.13" "（十三）批准省、自治区和直辖市的建置；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.14" "（十四）决定特别行政区的设立及其制度；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.15" "（十五）决定战争和和平的问题；"),.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((listedPower))

/-! ## 正式条文树的各项职权对照 -/
@[legal_auxiliary "穷尽表示动作的有限输入集合，并非每项职权"]
def actionUniverse : List Action := [.examine,.approve,.change,.revoke,.decide]

@[legal_auxiliary "有限表示的完备性证明，不是法定结论"]
theorem actionUniverse_complete (a : Action) : a ∈ actionUniverse := by cases a <;> decide

/-! ## 第62条第16项：其他职权的依据 -/

/-- 第16项要求有权主体就该具体事项是否应由最高国家权力机关行使作出认定；缺少认定时职权依据待定。
basis 是针对具体 matter 的外部依据评估；即使机关为人大，缺少依据仍不会从第16项自动产生具体权力。 -/
@[legal_model] def residualPower {Matter : Type} (actor : OrgId) (matter : Matter)
    (basis : Option (Matter → FactStatus)) : FactStatus :=
  let other : ComparisonConditions.Residual Matter :=
    .explicit (fun m => (basis.map (fun assess => assess m)).getD .undetermined)
  match residualScope .amended2018 with
  | none => .undetermined
  | some (holder,ground) =>
    (FactStatus.ofBool (actor == holder && ground == .highestStatePowerOrganMatter)).and
      (other.assess .negated matter)

@[deprecated residualPower (since := "2026-12-20"), legal_auxiliary "旧查询入口转发到正式条文派生模型"]
abbrev otherPower :
    {Matter : Type} → (actor : OrgId) → (matter : Matter) →
      (basis : Option (Matter → FactStatus)) → FactStatus := @residualPower


@[legal_model] def residualPowerModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 62 "1.16" "（十六）应当由最高国家权力机关行使的其他职权。"), methods := [.literal]
      conclusion := "全国人大行使应当由最高国家权力机关行使的其他职权。"
      scopeNote := "其他事项是否应属最高国家权力机关须有依据，缺证待定。" }
    (((fun actor matter basis => residualPower (Matter := _root_.Unit) actor matter basis)))

end CnLaw.Semantics.Constitution.ListedPowers

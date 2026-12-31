import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«063-CongressRemoval»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.Metadata.Declarations
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.PowerVocabulary
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Generated.Corpus.Constitution
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Kernel.Syntax.Tree.Threshold

/-!
# 全国人大的人事选举、决定人选与罢免（第62条第4—9项、第63条第1—6项）

2018年修正文本以职务、行为、必要提名依据分别建模；个案资格、投票与程序不在本模块内。

## 职务列举与提名证据
第62条既包括选举主席、副主席、军委主席以及监察、法院、检察机关负责人，也包括按特定提名者决定国务院或军委有关人选。
“选举”与“决定人选”不是同一动作；模型中提名依据由职务路线确定，缺证不得等同于提名条件满足。
第63条罢免列举与第62条人选路线共用职务类型，但本条并未明示与选择路线相同的提名条件。
具体资格、投票有效性、提名提请是否真实及实际任免程序由其他法源与事实核对。
-/

-- Keep finite checks in proofs. Program projections read the original value
-- without traversing the office table again to construct a subtype.
private theorem checkedProjection {α : Type} (value : Option α) (test : α → Prop)
    [DecidablePred test] (ok : value.any (fun a => decide (test a)) = true) :
    value.isSome = true ∧ ∀ h : value.isSome = true, test (value.get h) := by
  cases value with
  | none => cases ok
  | some a =>
    change decide (test a) = true at ok
    exact ⟨rfl, fun _ => of_decide_eq_true ok⟩

/-- Assemble checked data and its proof while the predicate and source
remain abstract. Consumers project the same value and property rather than
asking conversion to normalize a concrete source model. -/
private def checkedValue {α : Type} (value : Option α) (test : α → Prop)
    (proof : value.isSome = true ∧ ∀ h : value.isSome = true, test (value.get h)) :
    {data : α // test data} :=
  ⟨value.get proof.1, proof.2 proof.1⟩

namespace CnLaw.Semantics.Constitution.CongressRemoval
open CnLaw.Semantics.Constitution

open CnLaw.Syntax.Static CnLaw.Objects GeneralPrinciple StateInstitution

private abbrev RemovalModel :=
  CnLaw.LegalModel (ObjectId × CnLaw.NKind × Personnel.Action × List (List Personnel.Power))

private def convertedRemoval : Option RemovalModel := do
  let db ← (CnLaw.Syntax.Static.Corpus.registryFor CnLaw.Generated.Corpus.Constitution.archive
    CnLaw.Semantics.Constitution.articlePreparedWindows.referenceFor?
    [article1, article2, article62, article63, CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble]).toOption
  let s ← (db.atEdition (article63.key `removals) .amended2018).toOption
  let actor ← (← (query s `removals.congress).toOption).cursor.objectId.toOption
  let mode ← (← (query s `removals.authorityMode).toOption).cursor.modality
  let action ← Personnel.Action.ofObjectId (← (← (query s `removals.removeAction).toOption).cursor.identity)
  guard (mode == .power && action == .remove)
  let operation := (← (query s `removals.holders).toOption).cursor
  let list := (← (query s `removals.offices).toOption).cursor
  let members ← (operation.exactOfficeHolders list).toOption
  let items ← list.children
  let rows ← items.mapM fun item => do
    let group := members.filter (·.item.id == item.id)
    guard (!group.isEmpty)
    group.mapM fun member => do
      let office ← Personnel.Office.ofObjectId (← member.member.identity)
      guard (member.owner.identity == some (Personnel.officeBody office))
      return (⟨actor,action,office,none⟩ : Personnel.Power)
  return ⟨{ source := s.record.site.source, methods := [.literal]
            conclusion := "按原文各项读取罢免机关与职务。"
            scopeNote := "列明罢免权限，不推定已罢免。" }, (actor,mode,action,rows)⟩

-- One exact certificate for the actual source. Keep the proof predicate
-- named so projections do not re-run conversion on the selected corpus.
private def validRemoval (model : RemovalModel) : Prop :=
  Personnel.Action.remove = model.expected.2.2.1 ∧
  Personnel.officeUniverse.all (fun office =>
    (model.expected.2.2.2.flatten.find? (·.office == office)).isSome) = true

private theorem currentCertificate :
    convertedRemoval.isSome = true ∧ ∀ h : convertedRemoval.isSome = true,
      validRemoval (convertedRemoval.get h) :=
  @checkedProjection RemovalModel convertedRemoval validRemoval
    (fun model => by unfold validRemoval; infer_instance) (by decide +kernel)

private def currentChecked : {model : RemovalModel // validRemoval model} :=
  checkedValue convertedRemoval validRemoval currentCertificate

@[legal_model]
def current : CnLaw.LegalModel
    (ObjectId × CnLaw.NKind × Personnel.Action × List (List Personnel.Power)) :=
  currentChecked.1

private theorem currentChecks : validRemoval current :=
  currentChecked.2

theorem currentAction : Personnel.Action.remove = current.expected.2.2.1 :=
  currentChecks.1

private theorem currentCoversOffices :
    Personnel.officeUniverse.all (fun office =>
      (current.expected.2.2.2.flatten.find? (·.office == office)).isSome) = true :=
  currentChecks.2

end CnLaw.Semantics.Constitution.CongressRemoval

namespace CnLaw.Semantics.Constitution.Personnel

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第62条第4—9项：选举与决定人选 -/

open CnLaw.Syntax CnLaw.Objects

open CnLaw.Syntax.Static GeneralPrinciple StateInstitution

private def roles {db : Registry Edition} {key} {s : Selected db key} {α : Type}
    (roots : List (Cursor s)) (decode : ObjectId → Option α) : Option (List α) := do
  let mut result := []
  for root in roots do
    for i in [root.node.start:root.id+1] do
      let word ← Cursor.at? s i
      unless word.node.children.isEmpty do continue
      if let some role := word.identity.bind decode then result := role :: result
  return result.reverse

private def selectionForItem {db : Registry Edition} {key} {s : Selected db key}
    (item : PowerItem s) : Option (List Power) := do
  let actor ← (← item.subject).objectId.toOption
  let exercises ← (item.exercisesMatching Action.ofObjectId).toOption
  let mut routes := []
  for (action,clause) in exercises do
    let nominees ← roles (clause.conditions ++ clause.qualifications) Nominator.ofObjectId
    let nominee ← match action, nominees with
      | .elect, [] => some none
      | .decideNominee, [n] => some (some n)
      | _, _ => none
    let offices ← roles clause.arguments Office.ofObjectId
    guard (!offices.isEmpty)
    for office in offices do routes := (⟨actor,action,office,nominee⟩ : Power) :: routes
  return routes.reverse

@[legal_auxiliary "Read only the selected nomination and election clauses in their printed order"]
def selectionItemRoutesFor (e : Edition) : Option (List (List Power)) := do
  let db ← (CnLaw.Syntax.Static.Corpus.registryFor CnLaw.Generated.Corpus.Constitution.archive
    CnLaw.Semantics.Constitution.articlePreparedWindows.referenceFor?
    [article1, article2, article62, CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble]).toOption
  let s ← (db.atEdition (article62.key `powers) e).toOption
  let list := (← (query s `powers.items).toOption).cursor
  let mut rows := []
  for item in ← list.governedPowers.toOption do
    let powers ← selectionForItem item
    if !powers.isEmpty then rows := powers :: rows
  return rows.reverse

private abbrev selectedRows := selectionItemRoutesFor .amended2018

private def validSelection (rows : List (List Power)) : Prop :=
  officeUniverse.all (fun office => (rows.flatten.find? (·.office == office)).isSome) = true ∧
  rows.flatten.all (fun power => decide (power.actor = npcOrgId)) = true

private theorem selectionCertificate :
    selectedRows.isSome = true ∧ ∀ h : selectedRows.isSome = true,
      validSelection (selectedRows.get h) :=
  @checkedProjection (List (List Power)) selectedRows validSelection
    (fun rows => by unfold validSelection; infer_instance) (by decide +kernel)

private def selectionChecked : {rows : List (List Power) // validSelection rows} :=
  checkedValue selectedRows validSelection selectionCertificate

@[legal_auxiliary "从正式条文树读取按印刷项分组的权能"]
def selectionItemRoutes : List (List Power) :=
  selectionChecked.1

private theorem selectionChecks : validSelection selectionItemRoutes :=
  selectionChecked.2

@[legal_auxiliary "查询第六十二条 2018 年版的选择路线"]
private def selectionRoutes : List Power := selectionItemRoutes.flatten

@[legal_auxiliary "以正式句树证明既有全域查询覆盖 2018 年职务"]
private theorem selectionHasOffice :
    officeUniverse.all (fun office => (selectionRoutes.find? (·.office == office)).isSome) = true :=
  by
    delta selectionRoutes
    exact selectionChecks.1

@[legal_auxiliary "对已证明覆盖职务全集的路线执行全域查询"]
private def coveredOfficeRoute (routes : List Power)
    (covers : officeUniverse.all (fun office => (routes.find? (·.office == office)).isSome) = true)
    (office : Office) : Power :=
  (routes.find? (·.office == office)).get
    ((List.all_eq_true (l := officeUniverse)
      (p := fun candidate => (routes.find? (·.office == candidate)).isSome)).mp
        covers office (officeUniverse_complete office))

/-- 既有全域入口读取第六十二条 2018 年版的树模型。 -/
@[legal_model] def selectionForOffice : Office → Power :=
  coveredOfficeRoute selectionRoutes selectionHasOffice

/-- A point query is the same route as a lookup in the certified table.
Use this equation to consume a checked table without reducing its source again. -/
theorem selectionForOffice_find (office : Office) :
    selectionItemRoutes.flatten.find? (·.office == office) = some (selectionForOffice office) := by
  unfold selectionForOffice coveredOfficeRoute selectionRoutes
  rw [Option.some_get]

private theorem selectedActors :
    selectionItemRoutes.flatten.all (fun power => decide (power.actor = npcOrgId)) = true :=
  selectionChecks.2

private theorem actorOfMember (routes : List Power) (power : Power)
    (actors : routes.all (fun row => decide (row.actor = npcOrgId)) = true)
    (member : power ∈ routes) : power.actor = npcOrgId :=
  of_decide_eq_true ((List.all_eq_true.mp actors) power member)

/-- Every total legacy lookup reads a row in the checked selected table.
Use its source actor proof, without re-reducing the selected corpus. -/
theorem selectionForOffice_actor (office : Office) :
    (selectionForOffice office).actor = npcOrgId := by
  have member : selectionForOffice office ∈ selectionItemRoutes.flatten :=
    List.mem_of_find?_eq_some (selectionForOffice_find office)
  exact actorOfMember selectionItemRoutes.flatten (selectionForOffice office) selectedActors member

@[deprecated selectionForOffice (since := "2026-12-20"), legal_auxiliary "旧查询入口转发到正式条文派生模型"]
abbrev selection : Office → Power := selectionForOffice

/-- 外部认定须对应指定提名人及本次人选。此处核验提名条件，任命最终效力另行判断。
有提名者时核对相应外部认定，没有本条明列提名条件时不增造该事实要求；不判断其他任职手续。 -/
@[legal_model] def Power.nominationEvidence (power : Power) (assessment : Nominator → FactStatus) : FactStatus :=
  power.nomination.elim .established assessment


private def selectionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
    { source := (editionFamily.source .amended2018 62 "1.4" "（四）选举中华人民共和国主席、副主席；"), methods := [.literal]
      conclusion := "全国人大按所列职务分别选举或根据特定提名人决定人选。"
      scopeNote := "提名须针对该次人选；决定人选不等同于任命生效。"
      supporting := [⟨(editionFamily.source .amended2018 62 "1.5" "（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(editionFamily.source .amended2018 62 "1.6" "（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(editionFamily.source .amended2018 62 "1.7" "（七）选举国家监察委员会主任；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(editionFamily.source .amended2018 62 "1.8" "（八）选举最高人民法院院长；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(editionFamily.source .amended2018 62 "1.9" "（九）选举最高人民检察院检察长；"),.relatedProvision,"同一判断所涉独立条文。"⟩] }

@[legal_model] def selectionRouteModelBinding :=
  CnLaw.LegalModel.mk selectionReading (selectionForOffice, Power.nominationEvidence)

/-! ## 第63条第1—6项：罢免职务 -/

@[legal_auxiliary "按正式条文树读取 2018 年版罢免各项"]
def removalItemRoutes : List (List Power) :=
  CongressRemoval.current.expected.2.2.2

@[legal_auxiliary "由正式树核验 2018 年兼容查询覆盖全部职位值"]
private theorem removalHasOffice :
    officeUniverse.all (fun office => (removalItemRoutes.flatten.find? (·.office == office)).isSome) = true := by
  delta removalItemRoutes
  exact CongressRemoval.currentCoversOffices

/-- 2018 年罢免职务查询使用同一正式条文树。 -/
@[legal_model] def removalForOffice : Office → Power :=
  coveredOfficeRoute removalItemRoutes.flatten removalHasOffice

@[deprecated removalForOffice (since := "2026-12-20"), legal_auxiliary "旧查询入口转发到正式条文派生模型"]
abbrev removal : Office → Power := removalForOffice

@[legal_model] def removalRouteModelBinding :=
  CnLaw.LegalModel.mk
    { source := (editionFamily.source .amended2018 63 "1.1" "（一）中华人民共和国主席、副主席；"), methods := [.literal]
      conclusion := "全国人大有权罢免各项所列职务。"
      scopeNote := "本条未列提名条件，其他程序法源另查。"
      supporting := [⟨(editionFamily.source .amended2018 63 "1.2" "（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(editionFamily.source .amended2018 63 "1.3" "（三）中央军事委员会主席和中央军事委员会其他组成人员；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(editionFamily.source .amended2018 63 "1.4" "（四）国家监察委员会主任；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(editionFamily.source .amended2018 63 "1.5" "（五）最高人民法院院长；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(editionFamily.source .amended2018 63 "1.6" "（六）最高人民检察院检察长。"),.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((removalForOffice))

end CnLaw.Semantics.Constitution.Personnel

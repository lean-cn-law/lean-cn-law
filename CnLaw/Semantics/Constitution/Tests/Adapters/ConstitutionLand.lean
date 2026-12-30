-- @audit-support
import Lean.Elab.Tactic.Basic
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»

open CnLaw.Semantics.Constitution.Tests.Sources

/-! 第十条第一款。仅城市土地归属已与独立规范记录对照。 -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLand
open CnLawNormVerify CnLawNormVerify.ArticleAlignment CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization GeneralPrinciple Land

private def urban {db : Registry Edition} {key : ProvisionId}
    {s : Selected db key} (root : Cursor s) (kind : NKind) : Option Norm := do
  let [subject,predicate,_] ← root.children | none
  let [location,parcel] ← subject.children | none
  let [city,_] ← location.children | none
  let [land] ← parcel.children | none
  let [relation,holding] ← predicate.children | none
  let [state,mode] ← holding.children | none
  let clause ← (query s `urbanLand).toOption
  let plan ← (clause.definitionCase predicate state).toOption
  guard (clause.id == root.id && location.node.row.grammar.adjunction &&
    relation.identity == some ⟨"cn.constitution.art10.urbanLandHolding"⟩ &&
    mode.identity == some ⟨"cn.constitution.art10.stateLandOwnership"⟩ &&
    plan.value == ⟨"cn-prc"⟩ &&
    plan.inputs.map (·.2.1.id) == [city.id,land.id] &&
    plan.inputs.map (·.2.2.key) == ["cn.constitution.art10.urbanArea","cn.constitution.art10.land"])
  let statuses := [FactStatus.established,.negated,.undetermined]
  for force in statuses do
    for parcelStatus in statuses do
      for area in statuses do
        let actual := plan.evaluate force fun node _ =>
          if node.id == land.id then parcelStatus else area
        let expected := FactStatus.all [force,parcelStatus,area]
        guard (actual == (expected,if expected == .established then some ⟨"cn-prc"⟩ else none))
  simplePredication root kind

private def reviewInputs : List Author := registered_articles%

def ownership : CheckedSentence.Binding Edition :=
  ⟨article10,reviewed2018 reviewInputs article10 `urbanLand
    [`urbanLand.normEffect] .definition urban⟩

#guard ownership.describe.isSome

/- The proof uses a source-local registry, not a closed reduction of every
unrelated sentence in the review's wider input roster. The first paragraphs
of Articles 1 and 10 are complete independent source paragraphs; the
Preamble paragraph containing the first state identity is also complete.
All are projections of the actual registered author articles, not new trees.
-/
private def proofInputs : List Author :=
  [ {article1 with sentences := article1.sentences.filter (·.owner == `stateNature)},
    {article10 with sentences := article10.sentences.filter (·.owner == `urbanLand)},
    CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble ]

-- The source-local proof uses the same actual source rows, coordinates and
-- selected identity as the full independent positive review. It neither
-- supplies a new fact nor treats a missing dependency as successful.
#guard (show Option Bool from do
  let wide ← (HistoricalCorpus.registryFor reviewInputs).toOption
  let localDb ← (HistoricalCorpus.registryFor proofInputs).toOption
  for key in [article1.key `stateNature, article10.key `urbanLand,
      CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble.key `paragraph5sentence1_1982] do
    let a ← (wide.atEdition key .amended2018).toOption
    let b ← (localDb.atEdition key .amended2018).toOption
    guard (a.record.site == b.record.site &&
      a.record.tree.index.text == b.record.tree.index.text &&
      a.record.tree.index.parents == b.record.tree.index.parents &&
      decide (a.record.tree.index.nodes.toList.map (·.row) = b.record.tree.index.nodes.toList.map (·.row)))
  let key := article10.key `urbanLand
  let a ← (wide.atEdition key .amended2018).toOption
  let b ← (localDb.atEdition key .amended2018).toOption
  let wideState ← (query a `urbanLand.state).toOption
  let localState ← (query b `urbanLand.state).toOption
  return wideState.cursor.identity == some ⟨"cn-prc"⟩ &&
    localState.cursor.identity == wideState.cursor.identity).getD false

/- The independent snapshot is not used to compute this theorem. The
closed part reads the actual 2018 selection, then reduction leaves only
the input function and the external applicability evidence. -/
private def selected (force : FactStatus) (facts : ObjectId → FactStatus) :
    Option (FactStatus × Option ObjectId) := do
  let db ← (HistoricalCorpus.registryFor proofInputs).toOption
  let s ← (db.atEdition (article10.key `urbanLand) .amended2018).toOption
  let clause ← (query s `urbanLand).toOption
  let predicate := (← (query s `urbanLand.normEffect).toOption).cursor
  let target := (← (query s `urbanLand.state).toOption).cursor
  let plan ← (clause.definitionCase predicate target).toOption
  return plan.evaluate force (fun _ id => facts id)

example (force : FactStatus) (facts : ObjectId → FactStatus) :
    selected force facts =
      some (let status := FactStatus.all [force,facts ⟨"cn.constitution.art10.land"⟩,
          facts ⟨"cn.constitution.art10.urbanArea"⟩]
        (status,if status == .established then some (⟨"cn-prc"⟩ : ObjectId) else none)) := by
  let city := facts ⟨"cn.constitution.art10.urbanArea"⟩
  let land := facts ⟨"cn.constitution.art10.land"⟩
  have h : selected force facts =
      some (let status := force.and (city.and land)
        (status,if status == .established then some (⟨"cn-prc"⟩ : ObjectId) else none)) := by
    -- Emit just Eq.refl. The kernel checks its type against the full
    -- selected-source equality, including both occurrence bindings.
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      let some (_,lhs,_) := (← goal.getType).eq? | throwError "expected equality"
      Lean.Elab.Tactic.closeMainGoal `rfl (← Lean.Meta.mkEqRefl lhs)
  rw [h]
  change _ = some (let status := FactStatus.all [force,land,city]
    (status,if status == .established then some (⟨"cn-prc"⟩ : ObjectId) else none))
  cases force <;> cases city <;> cases land <;> rfl

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLand

-- @audit-support
import CnLawNormVerify.CheckedSentence
import CnLaw.Kernel.Syntax.Query.SourceQueries.Contracts
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»

/-! 第十条第一款。城市土地归属由树中的主体、关系和证据查询确定。
其余句保留为尚未接入本比较的独立记录。 -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLand
open CnLawNormVerify
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.LegalModel
open CnLaw.Semantics.Constitution.Land
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLawNormVerify.ArticleAlignment

def projection := article10.reviewProjection.get
def current := urbanLand.modelAtKnown .amended2018
private def articles : List CompiledArticle := normverify_compiled_articles

abbrev OwnershipQuery :=
  FactStatus → (ObjectId → FactStatus) → Option (FactStatus × Option ObjectId)

abbrev UrbanHoldingRule := RulePair.Rule (FactStatus × FactStatus × FactStatus)
  (PropertyAttribution ObjectId (ObjectId × ObjectId)) FactStatus

/-- This adapter only renders the actual selected rule conclusion for the
independent Norm comparison. Selection failure is not unknown case evidence. -/
def ownershipResult (query : SourceQuery ReviewTypeBinding UrbanHoldingRule)
    (force : FactStatus) (facts : ObjectId → FactStatus) :
    Option (FactStatus × Option ObjectId) := do
  let answer ← (query.evaluate (⟨force, facts⟩ : RuleCase (ObjectId → FactStatus))).toOption
  return Observation.conclusion answer.status answer.candidate.expected.subject

def ownershipQuery : OwnershipQuery := fun force facts => do
  let some query := urbanLand.ownership.queryAt .amended2018 | none
  ownershipResult query force facts

-- The independent record describes ownership. The three-valued evidence
-- policy is a separate check of the executable model, including missing facts.
private def validOwnership (query : OwnershipQuery) : Bool :=
  let m := current.expected
  let holding := m.ownership.effect
  let statuses : List FactStatus := [.established, .negated, .undetermined]
  urbanLand.city.key == "cn.constitution.art10.urbanArea" && urbanLand.land.key == "cn.constitution.art10.land" &&
  urbanLand.state == stateNature.subject && holding.subject == urbanLand.state &&
  holding.property == (urbanLand.holdingRelation, urbanLand.holdingMode) &&
  urbanLand.holdingRelation.key == "cn.constitution.art10.urbanLandHolding" &&
  urbanLand.holdingMode.key == "cn.constitution.art10.stateLandOwnership" &&
  statuses.all fun force => statuses.all fun land => statuses.all fun city =>
    let facts := fun key => if key == urbanLand.land then land else if key == urbanLand.city then city else .undetermined
    let status := FactStatus.all [force, land, city]
    m.ownership.activeStatus (force, city, land) == status &&
    query force facts == some (status, if status == .established then some stateNature.subject else none)

-- Select by the model's versioned source and discovered declaration. The
-- snapshot supplies no input to the model or the subject/predicate split.
def compareOwnership (base : Snapshot) (bindings : List CompiledRelation)
    (query : OwnershipQuery := ownershipQuery) :=
  let results := comparePayloads base articles bindings fun name sentence effect => do
    let [declared] := bindings.filter (·.sentence == name) | none
    guard (declared.declaration == ``urbanLand.normEffect && sentence.source == current.reading.source &&
      name == (``urbanLand.ownership).getPrefix && effect.distribution.isNone &&
      validOwnership query)
    simplePredication sentence effect.kind
  results.filter fun (source, _) => source.provision.article == current.provision.article

def results (snapshot : Snapshot) :=
  compareOwnership snapshot normverify_relational_effects

def evidence (source : LawSource.SourceText) (snapshot : Snapshot) :=
  CheckedSentence.evidence source snapshot (results snapshot)

def checkedEvidence {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) :=
  evidence model.reading.source snapshot

def regressions {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) :=
  CheckedSentence.regressions model snapshot evidence

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLand

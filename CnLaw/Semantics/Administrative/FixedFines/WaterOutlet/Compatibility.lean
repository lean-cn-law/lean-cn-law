import CnLaw.Semantics.Administrative.FixedFines.WaterOutlet.SourceFormula
import CnLaw.Generated.Corpus.National.cn_07_007
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Kernel.Syntax.Reference.Competition.Grouping
import CnLaw.Semantics.Shared.FixedFine

/-! Deprecated, mathematical Boolean abstraction of the selected authoritative
source *program*. These flags are already-established hypothetical conditions,
not case evidence. No possible result here constitutes a legal case judgment;
canonical case validation is exclusively PreparedGroupingReadings.prepareScopedCase
and GroupingQuantityConclusion.assess. -/
namespace CnLaw.Semantics.FixedFine.WaterOutlet.Compatibility
open CnLaw CnLaw.Organization CnLaw.Syntax.Static CnLaw.Syntax.Static.Corpus
open CnLaw.LegalModel CnLaw.Interpretation CnLaw.Syntax

private structure MathematicalSource where
  program : PreparedGroupingProgram
  roster : GroupingReadings
  band : Route

private def source : Option MathematicalSource := do
  let db ← (Corpus.registryFor CnLaw.Generated.Corpus.National.cn_07_007.archive
    editionFamily.reference? [article67]).toOption
  let s ← (db.atEdition SourceCertificate.sourceKey .amended2016).toOption
  let root ← (query s `outletPenalty).toOption
  let anchor ← (query s `outletPenalty.omissionGroup).toOption
  let verb ← (query s `outletPenalty.imposeFine).toOption
  let group ← (root.declaredGroupingPlans anchor).toOption
  let conclusion ← (group.quantityConclusion verb.cursor).toOption
  let lower := conclusion.band.lower
  let upper := conclusion.band.upper
  let band ← match conclusion.modality,lower.operation,upper.operation,
      lower.limit.scale,upper.limit.scale with
    | .duty,.ge,.le,.yuan,.yuan => some (.band false lower.limit.amount upper.limit.amount)
    | .permission,.ge,.le,.yuan,.yuan => some (.band true lower.limit.amount upper.limit.amount)
    | _,_,_,_,_ => none
  let program ← group.mathematicalProgram.toOption
  return ⟨program,group.roster,band⟩

private def routeBand : Option Route := source.map (·.band)

private def MathematicalSource.metadata (actual : MathematicalSource) (reading : Lean.Name) :
    Option (SupportedReadingProgram GroupingReadingSpec) := do
  return (← actual.roster.alternatives.find? (·.key == reading)).program

def metadata (reading : Lean.Name) : Option (SupportedReadingProgram GroupingReadingSpec) :=
  source.bind fun actual => actual.metadata reading

private def statuses (p i order late removed restored : FactStatus) :=
  source.bind fun actual => (actual.program.evaluate [p,i,order,late,removed,restored]).toOption

/-- The abstraction remains a theorem about a finite known Boolean input,
not an API for interpreting missing real observations as false. -/
def route (reading : Lean.Name) (p i order late a b : Bool) : Route :=
  ((do
    let row ← statuses (.ofBool p) (.ofBool i) (.ofBool order) (.ofBool late)
      (.ofBool (!a)) (.ofBool (!b))
    let status ← row.lookup reading
    if status == .established then routeBand else some .outside) : Option Route).getD .outside

private def expectedFormulas : List (Lean.Name × ConditionFormula) :=
  [(`bothMissing,SourceFormula.expected .all),(`anyMissing,SourceFormula.expected .any)]

private def expected (p i order late a b : FactStatus) : List (Lean.Name × FactStatus) :=
  [(`bothMissing, ((p.and i).and order).and (late.and (a.not.and b.not))),
   (`anyMissing, ((p.and i).and order).and (late.and (a.not.or b.not)))]

-- Abstract the original selected lookup and the original source program
-- composition. The actual historical registry is never normalized here.
private theorem verbHitFor {db : Registry Edition} {s : Selected db SourceCertificate.sourceKey}
    (verb : Cursor s)
    (selected : (query s `outletPenalty.imposeFine).toOption.map Hit.cursor = some verb) :
    ∃ hit : Hit s `outletPenalty.imposeFine,
      query s `outletPenalty.imposeFine = .ok hit ∧ hit.cursor = verb := by
  cases found : query s `outletPenalty.imposeFine with
  | error issue => simp [found,Except.toOption] at selected
  | ok hit =>
    have exactCursor : hit.cursor = verb := by simpa [found,Except.toOption] using selected
    exact ⟨hit,rfl,exactCursor⟩

private theorem sourceFromComponents (db : Registry Edition)
    (built : Corpus.registryFor SourceCertificate.archive editionFamily.reference? [article67] = .ok db)
    (s : Selected db SourceCertificate.sourceKey)
    (selected : db.atEdition SourceCertificate.sourceKey .amended2016 = .ok s)
    (root : Hit s `outletPenalty) (anchor : Hit s `outletPenalty.omissionGroup)
    (verb : Hit s `outletPenalty.imposeFine)
    (rootQuery : query s `outletPenalty = .ok root)
    (anchorQuery : query s `outletPenalty.omissionGroup = .ok anchor)
    (verbQuery : query s `outletPenalty.imposeFine = .ok verb)
    (group : PreparedGroupingReadings s) (program : PreparedGroupingProgram)
    (conclusion : GroupingQuantityConclusion group)
    (groupReady : root.declaredGroupingPlans anchor = .ok group)
    (programReady : group.mathematicalProgram = .ok program)
    (quantityReady : group.quantityConclusion verb.cursor = .ok conclusion)
    (modality : conclusion.modality = .duty)
    (lowerOp : conclusion.band.lower.operation = .ge) (upperOp : conclusion.band.upper.operation = .le)
    (lowerAmount : conclusion.band.lower.limit.amount = 50000)
    (upperAmount : conclusion.band.upper.limit.amount = 100000)
    (lowerScale : conclusion.band.lower.limit.scale = .yuan)
    (upperScale : conclusion.band.upper.limit.scale = .yuan) :
    source = some ⟨program,group.roster,.band false 50000 100000⟩ := by
  simp [source,built,selected,rootQuery,anchorQuery,verbQuery,groupReady,programReady,
    quantityReady,modality,lowerOp,upperOp,lowerAmount,upperAmount,lowerScale,upperScale,
    Except.toOption,bind,Option.bind] <;> rfl

private theorem source_spec :
    ∃ actual, source = some actual ∧ actual.band = .band false 50000 100000 ∧
      actual.roster = SourceQuantities.roster ∧
      actual.program.anchors = SourceFormula.locations ∧
      actual.program.formulas = expectedFormulas := by
  obtain ⟨db,built,s,selected,same,pinned,root,anchor,rootQuery,anchorQuery⟩ :=
    SourceFormula.actualSelectedHits
  obtain ⟨group,groupReady,roster,_,_,program,verb,conclusion,programReady,anchors,formulas,
    selectedVerb,quantityReady,_,_,kind,lk,uk,la,ua,lu,uu⟩ :=
    SourceFormula.selectedMathematicalProgram same pinned root anchor
  obtain ⟨hit,verbQuery,hitCursor⟩ := verbHitFor verb selectedVerb
  have actualQuantity : group.quantityConclusion hit.cursor = .ok conclusion := by
    rw [hitCursor]
    exact quantityReady
  have actual := sourceFromComponents db built s selected root anchor hit rootQuery anchorQuery
    verbQuery group program conclusion groupReady programReady actualQuantity kind lk uk la ua lu uu
  exact ⟨_,actual,rfl,roster,anchors,formulas⟩

private theorem band_exact : routeBand = some (.band false 50000 100000) := by
  obtain ⟨actual,eq,band,_,_,_⟩ := source_spec
  simp only [routeBand,eq,Option.map_some,band]

theorem metadata_status (reading : Lean.Name)
    (member : reading = `bothMissing ∨ reading = `anyMissing) :
    (metadata reading).map (·.status) = some .unverified := by
  obtain ⟨actual,eq,_,roster,_,_⟩ := source_spec
  simp only [metadata,eq,Option.bind_some,MathematicalSource.metadata,roster]
  rcases member with rfl | rfl <;> decide +kernel

theorem metadata_available (reading : Lean.Name)
    (member : reading = `bothMissing ∨ reading = `anyMissing) :
    (metadata reading).isSome = true := by
  have mapped := congrArg Option.isSome (metadata_status reading member)
  simpa only [Option.isSome_map,Option.isSome_some] using mapped

theorem metadata_get_status (reading : Lean.Name)
    (member : reading = `bothMissing ∨ reading = `anyMissing) :
    ((metadata reading).get (metadata_available reading member)).status = .unverified := by
  have mapped := congrArg
    (Option.map (fun program : SupportedReadingProgram GroupingReadingSpec => program.status))
    (Option.some_get (metadata_available reading member))
  exact Option.some.inj (mapped.trans (metadata_status reading member))

private theorem statuses_exact (p i order late a b : FactStatus) :
    statuses p i order late a b = some (expected p i order late a b) := by
  obtain ⟨actual,eq,_,_,anchors,formulas⟩ := source_spec
  have names := (congrArg (fun rows : List (Lean.Name × Nat) => rows.map Prod.fst) anchors).trans
    SourceFormula.locationNames
  have length : actual.program.anchors.length = 6 := by
    have size := congrArg List.length names
    simpa using size
  simp only [statuses,eq,Option.bind_some,PreparedGroupingProgram.evaluate,length,names,formulas]
  rfl

theorem both_route_exact (p i order late a b : Bool) :
    route `bothMissing p i order late a b =
      if p && i && order && late && a && b then .band false 50000 100000 else .outside := by
  unfold route
  rw [statuses_exact,band_exact]
  cases p <;> cases i <;> cases order <;> cases late <;> cases a <;> cases b <;> rfl

theorem any_route_exact (p i order late a b : Bool) :
    route `anyMissing p i order late a b =
      if p && i && order && late && (a || b) then .band false 50000 100000 else .outside := by
  unfold route
  rw [statuses_exact,band_exact]
  cases p <;> cases i <;> cases order <;> cases late <;> cases a <;> cases b <;> rfl

end CnLaw.Semantics.FixedFine.WaterOutlet.Compatibility

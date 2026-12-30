import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeMeasureOwnerGroups
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "measure-groups" titled "Selected measured owners" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S same source 1 "1"
    | NOUN .nsubj
      | NOUN .nmod
        | NOUN "chair" => model chair : ObjectId := ⟨"fixture.chair"⟩ => { explanation := "An actual office." }
        | CCONJ "and"
        | NOUN "deputy" .conj => model deputy : ObjectId := ⟨"fixture.deputy"⟩ => { explanation := "Another actual office." }
      | DET "each" .det => model eachFirst : ScopeQuantifier := .universal => { explanation := "Each term." }
      | NOUN "term" => model first : ObjectId := ⟨"fixture.term"⟩ => { explanation := "Comparable term." }
    | VERB as comparison
      | ADP .adjunction .obl
        | ADP "to"
        | NOUN .obl
          | NOUN "assembly" .nmod => model assembly : ObjectId := ⟨"fixture.assembly"⟩ => { explanation := "Other actual owner." }
          | DET "each" .det => model eachSecond : ScopeQuantifier := .universal => { explanation := "Each term." }
          | NOUN "term" => model second := same.first => { explanation := "Same quantity kind." }
      | ADJ "equal" => model equality : NumericComparison true true := .eq => { explanation := "Actual equality." }
    | PUNCT "."

private def editions := [Edition.enactedinitial,Edition.amendedlater]
private def chairId : ObjectId := ⟨"fixture.chair"⟩
private def deputyId : ObjectId := ⟨"fixture.deputy"⟩
private def assemblyId : ObjectId := ⟨"fixture.assembly"⟩
private def termId : ObjectId := ⟨"fixture.term"⟩

private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  guard (key == fixture.key `same)
  return ⟨key,⟨"fixture","native-measure-owner-digest",1,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition ref 1 "1" "chairanddeputyeachtermtoassemblyeachtermequal."⟩

private def realRegistry := (registry editionFamily.reference? (fun key ref => do
  let e ← editions.find? (fun e => editionFamily.reference? e == some ref)
  pin key e) pin [fixture]).toOption

private def selectedOwners (e : Edition) : Option Bool := do
  let db ← realRegistry
  let s ← (db.atEdition (fixture.key `same) e).toOption
  let frame ← (query s `same.comparison).toOption
  let group ← frame.cursor.comparisonOwnerGroup.toOption
  let chair ← group.forOwner? (some (.object chairId))
  let deputy ← group.forOwner? (some (.object deputyId))
  let chairSource ← (query s `same.chair).toOption
  let deputySource ← (query s `same.deputy).toOption
  let otherSource ← (query s `same.assembly).toOption
  let first ← (query s `same.first).toOption
  let second ← (query s `same.second).toOption
  let leftQ ← (query s `same.eachFirst).toOption
  let rightQ ← (query s `same.eachSecond).toOption
  let comparison ← (query s `same.equality).toOption
  let op := group.operands.operation
  return (group.forOwner? none).isNone && group.leftOwners == [chair,deputy] &&
    chair.occurrence != deputy.occurrence &&
    chair == ⟨chairSource.id,.object chairId⟩ && deputy == ⟨deputySource.id,.object deputyId⟩ &&
    group.rightOwner == ⟨otherSource.id,.object assemblyId⟩ &&
    group.operands.leftQuantity.id == first.id && group.operands.rightQuantity.id == second.id &&
    (← first.cursor.objectId.toOption) == termId && (← second.cursor.objectId.toOption) == termId &&
    group.operands.leftQuantifier.id == leftQ.id && group.operands.rightQuantifier.id == rightQ.id &&
    (← comparison.cursor.bound.toOption).meaning == some (.numericComparison op) &&
    op.test 5 5 && !op.test 5 6 &&
    (group.forOwner? (some (.object ⟨"wrong.owner"⟩))).isNone &&
    s.record.site == (← pin (fixture.key `same) e)

#guard editions.all fun e => selectedOwners e == some true

-- Change only the actual deputy's grammatical role, retaining every token
-- and the selected source. The reselected malformed group must reject it.
private def rejectsChangedOwner (e : Edition) : Option Bool := do
  let db ← realRegistry
  let key := fixture.key `same
  let s ← (db.atEdition key e).toOption
  let deputy ← (query s `same.deputy).toOption
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == deputy.id then {row with grammar := {row.grammar with dependency := some .obj}}
    else row
  let tree ← certify rows
  guard (rows != s.record.tree.rows && tree.index.text == s.record.tree.index.text &&
    !validate s s.record.site rows)
  let replacement : CnLaw.Syntax.Static.Record Label Bindings := ⟨s.record.site,tree⟩
  let alternate (id : ProvisionId) (version : Edition) :
      Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == key && version == e then Except.ok replacement else db.record id version
  let edited : Registry Edition := {db with record := alternate}
  let t ← (edited.atEdition key e).toOption
  let frame ← (query t `same.comparison).toOption
  return match frame.cursor.comparisonOwnerGroup with
    | .error _ => true
    | .ok group => (group.forOwner? (some (.object deputyId))).isNone

#guard editions.all fun e => rejectsChangedOwner e == some true

end NativeMeasureOwnerGroups

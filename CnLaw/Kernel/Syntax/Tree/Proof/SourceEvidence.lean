import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Compiler.Projection
import Lean.Meta.Eval
import Lean.Elab.Term

/-!
Proof-generation qualification only. This module is not imported by authors
or the runtime evaluator. The compiled candidate is just a hint; the
ordinary Lean kernel must check its exact equality to the existing index.
No native_decide, axiom, new tree or new legal source lookup.
-/
namespace CnLaw.Syntax.Static
open Lean Lean.Meta Lean.Elab Lean.Elab.Term

/-- Transport success of an existing first-order projection to its original
Except reader without reducing that reader again during constructor injection. -/
theorem exceptOkOfToOption {A F : Type} (result : Except F A) (value : A)
    (h : result.toOption = some value) : result = .ok value := by
  cases result with
  | error issue => simp [Except.toOption] at h
  | ok actual => exact congrArg Except.ok (Option.some.inj h)

theorem exceptOkGet {A F : Type} (result : Except F A)
    (ready : result.toOption.isSome = true) : result = .ok (result.toOption.get ready) :=
  exceptOkOfToOption result _ (Option.some_get ready).symm

/-- The original complete indexed lookup, restricted to the requested ids.
The result has exactly their order and length, and fails on an absent row. -/
abbrev Index.sparseRowsAt (index : Index G V) (ids : List Nat) :
    Option (List (Occurrence G V)) :=
  ids.mapM (fun i => index.nodes[i]?)

/-- Ordinary equality evidence consumed by existing Selected.cursors_fromNodes.
The source index and coordinate roster are in the type, not trusted fields. -/
abbrev Index.CheckedSparseRows (index : Index G V) (ids : List Nat) :=
  { rows : List (Occurrence G V) // index.sparseRowsAt ids = some rows }

def Index.checkedSparseRows (index : Index G V) (ids : List Nat)
    (rows : List (Occurrence G V)) (exactRows : index.sparseRowsAt ids = some rows) :
    index.CheckedSparseRows ids := ⟨rows,exactRows⟩

theorem Index.CheckedSparseRows.single {index : Index G V} {id : Nat}
    (witness : index.CheckedSparseRows [id]) : index.nodes[id]? = witness.val.head? := by
  have checked := witness.property
  cases actual : index.nodes[id]? with
  | none => simp [Index.sparseRowsAt,List.mapM_cons,actual] at checked
  | some row =>
    have same : [row] = witness.val := by
      simpa [Index.sparseRowsAt,List.mapM_cons,actual] using checked
    rw [← same]
    rfl

/- Reuse the actual compiler's Row/Label/Binding reification, just adding
the existing four structural occurrence fields. No decoding/interpretation. -/
deriving instance ToExpr for Occurrence

syntax (name := checkedSparseRowsTerm) "checked_sparse_rows% " term:max " at " term:max : term

/-- Candidate generation is meta-only. The constructed proof is Eq.refl:
wrong rows, wrong order or foreign index cannot be accepted by the kernel.
The exact closed index and id expressions remain in the checked term. -/
meta unsafe def checkedSparseRowsExpr (index ids : Expr) : TermElabM
    (List (Occurrence Label Bindings) × Expr) := do
    if index.hasFVar || ids.hasFVar || index.hasMVar || ids.hasMVar then
      throwError "sparse witness requires a closed actual index and coordinate list"
    let query ← mkAppM ``Index.sparseRowsAt #[index,ids]
    let result ← evalExpr (Option (List (Occurrence Label Bindings)))
      (toTypeExpr (Option (List (Occurrence Label Bindings)))) query
    let some rows := result | throwError "actual index has a missing requested row"
    let literal := toExpr rows
    let rhs := toExpr (some rows)
    let proof ← mkEqRefl rhs
    -- Explicit constructor application preserves the actual query in the
    -- result type. Lean's ordinary declaration check verifies conversion of
    -- Eq.refl; an incorrect evaluator result only makes elaboration fail.
    return (rows,mkAppN (Lean.mkConst ``Index.checkedSparseRows)
      #[toTypeExpr Label,toTypeExpr Bindings,index,ids,literal,proof])

@[term_elab checkedSparseRowsTerm] meta unsafe def elabCheckedSparseRows : TermElab :=
  fun stx _expected => do
    let index ← instantiateMVars (← elabTermEnsuringType stx[1]
      (mkApp2 (Lean.mkConst ``Index) (toTypeExpr Label) (toTypeExpr Bindings)))
    let ids ← instantiateMVars (← elabTermEnsuringType stx[3] (toTypeExpr (List Nat)))
    return (← checkedSparseRowsExpr index ids).2


/-- A closed discovery supplies literal coordinates only after the original
source query is checked. Consumers project the literal list without
normalizing its originating index in each declaration. -/
abbrev CheckedCoordinates (query : Option (List Nat)) :=
  { ids : List Nat // query = some ids }

def checkedCoordinates (query : Option (List Nat)) (ids : List Nat)
    (actual : query = some ids) : CheckedCoordinates query := ⟨ids,actual⟩

syntax (name := checkedCoordinatesTerm) "checked_coordinates% " term:max : term

@[term_elab checkedCoordinatesTerm] meta unsafe def elabCheckedCoordinates : TermElab :=
  fun stx _expected => do
    let query ← elabTermEnsuringType stx[1] (toTypeExpr (Option (List Nat)))
    Term.synthesizeSyntheticMVarsNoPostponing
    let query ← instantiateMVars query
    if query.hasFVar || query.hasMVar then
      throwError "coordinate certificate requires a closed original source query (fvar={query.hasFVar}, mvar={query.hasMVar})"
    let some ids ← evalExpr (Option (List Nat))
        (toTypeExpr (Option (List Nat))) query |
      throwError "source coordinate discovery is incomplete"
    let rhs := toExpr (some ids)
    let proof ← mkEqRefl rhs
    return mkAppN (Lean.mkConst ``checkedCoordinates) #[query,toExpr ids,proof]

/-- The full exact row certificate also authenticates any projection of
the same rows. No second sparse source representation or lookup. -/
theorem Index.CheckedSparseRows.project {A : Type} {index : Index G V} {ids : List Nat}
    (witness : index.CheckedSparseRows ids) (project : List (Occurrence G V) → A) :
    (index.sparseRowsAt ids).map project = some (project witness.val) := by
  exact congrArg (Option.map project) witness.property

/-- One original raw-index batch establishes arbitrary small projected
geometry for actual selected cursors. The checked evidence may come
from the full row certificate or directly from the compact projection. -/
theorem Selected.cursors_fromProjection {E Value A : Type} {db : Archive E Label Value}
    {key : ProvisionId} (s : Selected db key) (index : Index Label Value)
    (same : s.record.tree.index = index) (ids : List Nat)
    (project : List (Occurrence Label Value) → A) (expected : A)
    (checked : (index.sparseRowsAt ids).map project = some expected) :
    ∃ cursors : List (Cursor s), ids.mapM (Cursor.at? s) = some cursors ∧
      cursors.map (·.id) = ids ∧ project (cursors.map (·.node)) = expected := by
  cases raw : index.sparseRowsAt ids with
  | none => simp [raw] at checked
  | some rows =>
    have located : ids.mapM (fun i => s.record.tree.index.nodes[i]?) = some rows := by
      rw [same]
      exact raw
    obtain ⟨cursors,read,idsExact,nodesExact⟩ := s.cursors_fromNodes ids rows located
    have actual : project rows = expected := by
      simpa [raw] using checked
    refine ⟨cursors,read,idsExact,?_⟩
    rw [nodesExact]
    exact actual

-- The same proof-only generator supports arbitrary lightweight projected
-- fields, proposed by a discovery tool. A standard checked equality
-- replaces full-row reification in this mode. No eval result is trusted.
syntax (name := checkedSparseProjectionTerm) "checked_sparse_rows% " term:max " at " term:max
    " projecting " term:max " as " term:max : term
macro_rules
  | `(checked_sparse_rows% $index at $ids projecting $project as $expected) =>
    `(show (Index.sparseRowsAt $index $ids).map $project = some $expected from by decide +kernel)


-- The existing successful sparse roster can be consumed one coordinate
-- at a time without reducing the actual source index again. This is a
-- generic consequence of the original Option mapM, not a new lookup.
private theorem mapM_lookupAt {A B : Type} (read : A → Option B)
    (ids : List A) (rows : List B) (checked : ids.mapM read = some rows) (i : Nat) :
    (ids[i]?).bind read = rows[i]? := by
  induction ids generalizing rows i with
  | nil =>
    have same : ([] : List B) = rows := Option.some.inj checked
    subst rows
    rfl
  | cons id rest ih =>
    cases found : read id with
    | none => simp [List.mapM_cons,found,bind,Option.bind] at checked
    | some value =>
      cases tail : rest.mapM read with
      | none => simp [List.mapM_cons,found,tail,bind,Option.bind] at checked
      | some values =>
        have same : value :: values = rows := by
          simpa [List.mapM_cons,found,tail,bind,Option.bind] using checked
        subst rows
        cases i with
        | zero => exact found
        | succ i => exact ih values tail i

/-- Every projected name/coordinate still uses the original exact
mapM query. There is no independent coordinate table. -/
theorem CheckedCoordinates.lookupAt {A : Type} (keys : List A) (read : A → Option Nat)
    (witness : CheckedCoordinates (keys.mapM read)) (i : Nat) :
    (keys[i]?).bind read = witness.val[i]? :=
  mapM_lookupAt read keys witness.val witness.property i

theorem Index.CheckedSparseRows.lookupAt {index : Index G V} {ids : List Nat}
    (witness : index.CheckedSparseRows ids) (i : Nat) :
    (ids[i]?).bind (fun id => index.nodes[id]?) = witness.val[i]? :=
  mapM_lookupAt _ ids witness.val witness.property i

end CnLaw.Syntax.Static

namespace CnLaw.Syntax.Static.Corpus
open CnLaw CnLaw.Syntax.Static

/-- The original validated template registry is created once; callers
may certify any number of its actual locally read source points. -/
theorem registryFor_checkedTemplatePoints {E : Type} [DecidableEq E]
    (archive : CorpusData E) (reference : E → Option Edition.Reference)
    (first : Article E Label Bindings) (rest : List (Article E Label Bindings))
    (uniqueOwners : ((ownerEntries (first :: rest)).map (·.1.key)).Nodup)
    (instrument : (first :: rest).all (·.instrument == first.instrument) = true)
    (geometry : declarationGeometryValid (first :: rest) = true)
    (roster : ((first :: rest).mapM Article.entryTemplates).toOption.map (fun rows =>
      decide ((rows.flatten.map (·.identity.key)).Nodup) &&
        rows.flatten.all (fun r => !r.identity.key.isEmpty)) = some true) :
    ∃ db, registryFor archive reference (first :: rest) = .ok db ∧ db.reference = reference ∧
      ∀ (key : ProvisionId) (article : Article E Label Bindings) (template : EntryTemplate E Label Bindings),
        ((first :: rest).mapM Article.entryTemplates).toOption.bind (fun rows =>
          rows.flatten.find? (fun item => item.identity == key)) = some template →
        (first :: rest).filter (fun a => a.sentences.any (fun s => a.key s.owner == key)) = [article] →
        db.corpus key = corpus archive (first :: rest) key ∧ template.identity = key ∧
          (∀ edition, db.record key edition = (template.bindPin (pin archive (first :: rest))).read edition) := by
  cases sourceTemplates : (first :: rest).mapM Article.entryTemplates with
  | error issue => simp [sourceTemplates,Except.toOption] at roster
  | ok templates =>
    have valid : decide ((templates.flatten.map (·.identity.key)).Nodup) &&
        templates.flatten.all (fun r => !r.identity.key.isEmpty) = true := by
      simpa [sourceTemplates,Except.toOption] using roster
    have parts := Bool.and_eq_true_iff.mp valid
    have unique : (templates.flatten.map (·.identity.key)).Nodup := of_decide_eq_true parts.1
    have nonempty : ∀ entry ∈ templates.flatten, ¬ entry.identity.key.isEmpty := by
      intro entry member
      have good := List.all_eq_true.mp parts.2 entry member
      simpa using good
    obtain ⟨db,built,reference',points⟩ := registryFor_stableTemplates_complete
      archive reference first rest templates uniqueOwners instrument geometry sourceTemplates unique nonempty
    refine ⟨db,built,reference',?_⟩
    intro key article template found uniqueOwner
    have selectedTemplate : templates.flatten.find? (fun item => item.identity == key) = some template := by
      simpa [sourceTemplates,Except.toOption] using found
    have ownerSelected : article ∈ (first :: rest).filter
        (fun a => a.sentences.any (fun sentence => a.key sentence.owner == key)) := by
      rw [uniqueOwner]
      simp
    obtain ⟨articleMember,articleOwns⟩ := List.mem_filter.mp ownerSelected
    obtain ⟨sentence,sentenceMember,keyEq⟩ := List.any_eq_true.mp articleOwns
    have ownerMember : (key,article) ∈ ownerEntries (first :: rest) := by
      rw [← beq_iff_eq.mp keyEq]
      exact memOwnerEntries (first :: rest) article sentence articleMember sentenceMember
    exact points key article template selectedTemplate ownerMember uniqueOwner

/-- Proof-only expression of the same actual stable template read. This
abbreviation replaces identical local witness expressions in independent
certificates; it is not a runtime source-selection API. -/
abbrev proofLocalRecord {E : Type} [DecidableEq E] (archive : CorpusData E)
    (articles : List (Article E Label Bindings)) (key : ProvisionId) (edition : E) : Except Failure (Record Label Bindings) := do
  let rows ← articles.mapM Article.entryTemplates
  let some template := rows.flatten.find? (fun item => item.identity == key) | throw .absent
  (template.bindPin (pin archive articles)).read edition

/-- A checked successful local record read can be transferred at every
actual point of the same registry. Exact owner selection is still required. -/
theorem registryFor_checkedLocalRecords {E : Type} [DecidableEq E]
    (archive : CorpusData E) (reference : E → Option Edition.Reference)
    (first : Article E Label Bindings) (rest : List (Article E Label Bindings))
    (uniqueOwners : ((ownerEntries (first :: rest)).map (·.1.key)).Nodup)
    (instrument : (first :: rest).all (·.instrument == first.instrument) = true)
    (geometry : declarationGeometryValid (first :: rest) = true)
    (roster : ((first :: rest).mapM Article.entryTemplates).toOption.map (fun rows =>
      decide ((rows.flatten.map (·.identity.key)).Nodup) &&
        rows.flatten.all (fun r => !r.identity.key.isEmpty)) = some true) :
    ∃ db, registryFor archive reference (first :: rest) = .ok db ∧ db.reference = reference ∧
      ∀ (key : ProvisionId) (article : Article E Label Bindings) (edition : E) (record : Record Label Bindings),
        (first :: rest).filter (fun a => a.sentences.any (fun s => a.key s.owner == key)) = [article] →
        proofLocalRecord archive (first :: rest) key edition = .ok record →
        db.corpus key = corpus archive (first :: rest) key ∧ db.record key edition = .ok record := by
  obtain ⟨db,built,reference',points⟩ := registryFor_checkedTemplatePoints
    archive reference first rest uniqueOwners instrument geometry roster
  refine ⟨db,built,reference',?_⟩
  intro key article edition record uniqueOwner localRead
  cases sourceTemplates : (first :: rest).mapM Article.entryTemplates with
  | error issue => simp [proofLocalRecord,sourceTemplates,bind,Except.bind] at localRead
  | ok templates =>
    cases found : templates.flatten.find? (fun item => item.identity == key) with
    | none => simp [proofLocalRecord,sourceTemplates,found,bind,Except.bind] at localRead
    | some template =>
      have selectedTemplate : ((first :: rest).mapM Article.entryTemplates).toOption.bind (fun rows =>
          rows.flatten.find? (fun item => item.identity == key)) = some template := by
        rw [sourceTemplates]
        exact found
      obtain ⟨corpus',_,records⟩ := points key article template selectedTemplate uniqueOwner
      have read : (template.bindPin (pin archive (first :: rest))).read edition = .ok record := by
        simpa [proofLocalRecord,sourceTemplates,found,bind,Except.bind] using localRead
      exact ⟨corpus',(records edition).trans read⟩

theorem registryFor_selectedPoint {E : Type} [DecidableEq E]
    (archive : CorpusData E) (reference : E → Option Edition.Reference)
    (first : Article E Label Bindings) (rest : List (Article E Label Bindings))
    (uniqueOwners : ((ownerEntries (first :: rest)).map (·.1.key)).Nodup)
    (instrument : (first :: rest).all (·.instrument == first.instrument) = true)
    (geometry : declarationGeometryValid (first :: rest) = true)
    (roster : ((first :: rest).mapM Article.entryTemplates).toOption.map (fun rows =>
      decide ((rows.flatten.map (·.identity.key)).Nodup) &&
        rows.flatten.all (fun r => !r.identity.key.isEmpty)) = some true)
    (key : ProvisionId) (article : Article E Label Bindings) (template : EntryTemplate E Label Bindings)
    (found : ((first :: rest).mapM Article.entryTemplates).toOption.bind (fun rows =>
      rows.flatten.find? (fun item => item.identity == key)) = some template)
    (uniqueOwner : (first :: rest).filter (fun a => a.sentences.any (fun s => a.key s.owner == key)) = [article])
    (edition : E) (ref : Edition.Reference) (record : Record Label Bindings)
    (localRead : (template.bindPin (pin archive (first :: rest))).read edition = .ok record)
    (referenceExact : reference edition = some ref)
    (pinned : corpus archive (first :: rest) key ref = some record.site)
    (siteMatch : record.site.matches key ref = true)
    (textMatch : (record.tree.index.text == record.site.source.quotation) = true)
    (law : record.site.source.provision.law = .registered ref.instrument)
    (version : record.site.source.provision.edition = ref.key)
    (owners : addressOwnerLookup (first :: rest) edition record.site.source.provision = .ok [key]) :
    ∃ db, registryFor archive reference (first :: rest) = .ok db ∧
      ∃ s : Selected db key, db.atEdition key edition = .ok s ∧
        s.record = record ∧ s.edition = edition ∧ s.ref = ref ∧
        db.exactSource (.unique s.edition s.ref) s.record.site.source = .ok s.record.site := by
  obtain ⟨db,built,reference',points⟩ := registryFor_checkedTemplatePoints
    archive reference first rest uniqueOwners instrument geometry roster
  obtain ⟨corpus',_,records⟩ := points key article template found uniqueOwner
  have identified : db.reference edition = some ref := by rw [reference']; exact referenceExact
  have registered : db.record key edition = .ok record := (records edition).trans localRead
  have actualPin : db.corpus key ref = some record.site := by rw [corpus']; exact pinned
  have verified : verify db key ref record = true := by
    simp [verify,siteMatch,actualPin,textMatch]
  have actualOwners : db.sourceOwners edition record.site.source.provision = .ok [key] := by
    rw [registryFor_sourceOwners_exact archive reference (first :: rest) db built]
    exact owners
  have exactSource := Archive.exactSource_single db edition ref key record.site
    identified law version actualOwners actualPin siteMatch
  exact ⟨db,built,Archive.selectedPoint_fromRecord db key edition ref record
    identified registered verified exactSource⟩

end CnLaw.Syntax.Static.Corpus

namespace CnLaw.Syntax.Static

/-- Read one existing checked batch coordinate without evaluating the
whole selected index. The literal row and coordinate are independently
checked against the same ordered roster. -/
theorem Index.CheckedSparseRows.locatedAt {index : Index Label Bindings} {ids : List Nat}
    (rows : index.CheckedSparseRows ids) (position id : Nat) (node : Occurrence Label Bindings)
    (coordinate : ids[position]? = some id) (actual : rows.val[position]? = some node) :
    index.nodes[id]? = some node := by
  have read := rows.lookupAt position
  rw [coordinate,actual] at read
  exact read

/-- Hydrate a selected cursor from that same batch. No additional raw
index read or unchecked source identity is introduced. -/
def Index.CheckedSparseRows.cursorAt {index : Index Label Bindings} {ids : List Nat}
    (rows : index.CheckedSparseRows ids) {E : Type} {db : Registry E} {key : ProvisionId}
    (s : Selected db key) (same : s.record.tree.index = index)
    (position id : Nat) (node : Occurrence Label Bindings)
    (coordinate : ids[position]? = some id) (actual : rows.val[position]? = some node) : Cursor s :=
  Cursor.fromIndex s index same id node (rows.locatedAt position id node coordinate actual)

-- One ordinary proof projection of a previously checked sparse row.
-- The selected cursor and coordinate are authenticated against the same
-- index; legal references are still read by the existing model reader.
abbrev Index.CheckedSparseRows.rowAt {index : Index Label Bindings} {ids : List Nat}
    (rows : index.CheckedSparseRows ids) (position : Nat)
    (ready : rows.val[position]?.isSome = true) : Occurrence Label Bindings :=
  (rows.val[position]?).get ready

private theorem sparseOptionExact {A : Type} (value : Option A) (ready : value.isSome = true) :
    value = some (value.get ready) := by cases value <;> simp at ready ⊢

/-- Hydrate one literal sparse row without repeating its indexed lookup. -/
def Index.CheckedSparseRows.cursorAtReady {index : Index Label Bindings} {ids : List Nat}
    (rows : index.CheckedSparseRows ids) {E : Type} {db : Registry E} {key : ProvisionId}
    (s : Selected db key) (same : s.record.tree.index = index)
    (position id : Nat) (coordinate : ids[position]? = some id)
    (ready : rows.val[position]?.isSome = true) : Cursor s :=
  rows.cursorAt s same position id (rows.rowAt position ready) coordinate (sparseOptionExact _ ready)

private theorem Index.CheckedSparseRows.selectedRow {index : Index Label Bindings} {ids : List Nat}
    (rows : index.CheckedSparseRows ids) {E : Type} {db : Registry E} {key : ProvisionId}
    (s : Selected db key) (same : s.record.tree.index = index)
    (c : Cursor s) (position id : Nat) (idEq : c.id = id)
    (coordinate : ids[position]? = some id) (ready : rows.val[position]?.isSome = true) :
    s.record.tree.index.nodes[c.id]? = some (rows.rowAt position ready) := by
  rw [idEq,same]
  exact rows.locatedAt position id _ coordinate (sparseOptionExact _ ready)

private abbrev directRowValue (row : Occurrence Label Bindings)
    (ready : (row.row.value.getD []).head?.isSome = true) : CnLaw.Syntax.SourcePayloadBinding :=
  (row.row.value.getD []).head?.get ready

private abbrev directReferenceFacts (row : Occurrence Label Bindings)
    (value : CnLaw.Syntax.SourcePayloadBinding) (who : CnLaw.Objects.ObjectRef) : Prop :=
  row.row.value = some [value] ∧
  (row.row.grammar.references.filterMap fun link => match link with
    | .alias n .. => some n | _ => none) = [] ∧
  (row.row.grammar.references.filterMap fun link => match link with
    | .exported term => some term | _ => none) = [] ∧
  (value.identity.isSome || value.referent.isSome) = true ∧
  (payloadReference value).toOption = some who

private theorem sparseReferenceExact (p : CnLaw.Syntax.SourcePayloadBinding)
    (who : CnLaw.Objects.ObjectRef)
    (h : (payloadReference p).toOption = some who) : payloadReference p = .ok who := by
  cases actual : payloadReference p with
  | error issue => simp [actual,Except.toOption] at h
  | ok result => exact congrArg Except.ok (Option.some.inj (by simpa [actual,Except.toOption] using h))

/-- Direct source reference from one certified sparse row. The expected
reference, payload cardinality, no-alias and no-export premises all remain
independent checked facts. No fallback for an unidentified payload. -/
theorem Index.CheckedSparseRows.directReferenceAt {index : Index Label Bindings} {ids : List Nat}
    (rows : index.CheckedSparseRows ids) {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId}
    (s : Selected db key) (same : s.record.tree.index = index)
    (c : Cursor s) (position id : Nat) (idEq : c.id = id)
    (coordinate : ids[position]? = some id) (ready : rows.val[position]?.isSome = true)
    (valueReady : ((rows.rowAt position ready).row.value.getD []).head?.isSome = true)
    (who : CnLaw.Objects.ObjectRef)
    (facts : directReferenceFacts (rows.rowAt position ready)
      (directRowValue (rows.rowAt position ready) valueReady) who) :
    c.objectReference = .ok who := by
  let row := rows.rowAt position ready
  let value := directRowValue row valueReady
  have located := rows.selectedRow s same c position id idEq coordinate ready
  obtain ⟨direct,aliases,noTerms,bearing,reference⟩ := facts
  have present : row.row.value.isSome = true := by
    change (rows.rowAt position ready).row.value.isSome = true
    rw [direct]
    rfl
  have h := c.head_fromDirect (c.field_fromLocated row located (fun r => r.row.value.isSome) true present)
  have payloads := c.semanticPayloads_fromDirect c value h
    (c.field_fromLocated row located (fun r => r.row.grammar.references.filterMap fun link =>
      match link with | .alias n .. => some n | _ => none) _ aliases)
    (c.field_fromLocated row located (fun r => r.row.value) _ direct)
  exact (c.objectReference_fromPayload value
    (c.field_fromLocated row located (fun r => r.row.grammar.references.filterMap fun link =>
      match link with | .exported term => some term | _ => none) _ noTerms)
    payloads bearing).trans (sparseReferenceExact _ _ reference)

/-- Direct object identity is the existing object-reference projection;
a real category cannot become a concrete object. -/
theorem Index.CheckedSparseRows.directObjectAt {index : Index Label Bindings} {ids : List Nat}
    (rows : index.CheckedSparseRows ids) {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId}
    (s : Selected db key) (same : s.record.tree.index = index)
    (c : Cursor s) (position id : Nat) (idEq : c.id = id)
    (coordinate : ids[position]? = some id) (ready : rows.val[position]?.isSome = true)
    (valueReady : ((rows.rowAt position ready).row.value.getD []).head?.isSome = true)
    (who : CnLaw.Objects.ObjectId)
    (facts : directReferenceFacts (rows.rowAt position ready)
      (directRowValue (rows.rowAt position ready) valueReady) (.object who)) :
    c.objectId = .ok who := by
  have ref := rows.directReferenceAt s same c position id idEq coordinate ready valueReady (.object who) facts
  simp [Cursor.objectId,ref,bind,Except.bind] <;> rfl

private abbrev aliasReferenceFacts (row : Occurrence Label Bindings) (written : Lean.Name) : Prop :=
  row.row.grammar.references.any (fun link => match link with | .alias .. => true | _ => false) = true ∧
  (row.row.grammar.references.filterMap fun link => match link with
    | .alias n .. => some n | _ => none) = [written] ∧
  row.row.value.getD [] = [] ∧ row.row.names.contains written = true ∧
  (row.row.grammar.references.filterMap fun link => match link with
    | .exported term => some term | _ => none) = []

/-- The existing registry callback supplies the actual alias payload.
The row must authenticate its own written alias and selected source. -/
theorem Index.CheckedSparseRows.aliasReferenceAt {index : Index Label Bindings} {ids : List Nat}
    (rows : index.CheckedSparseRows ids) {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId}
    (s : Selected db key) (same : s.record.tree.index = index)
    (c : Cursor s) (position id : Nat) (idEq : c.id = id)
    (coordinate : ids[position]? = some id) (ready : rows.val[position]?.isSome = true)
    (written : Lean.Name) (value : CnLaw.Syntax.SourcePayloadBinding)
    (who : CnLaw.Objects.ObjectRef)
    (facts : aliasReferenceFacts (rows.rowAt position ready) written)
    (resolved : db.model key s.edition written = .ok [value])
    (bearing : (value.identity.isSome || value.referent.isSome) = true)
    (reference : payloadReference value = .ok who) :
    c.objectReference = .ok who := by
  let row := rows.rowAt position ready
  have located := rows.selectedRow s same c position id idEq coordinate ready
  obtain ⟨present,aliases,noDirect,named,noTerms⟩ := facts
  have h := c.head_fromAlias (c.field_fromLocated row located
    (fun r => r.row.grammar.references.any (fun link => match link with | .alias .. => true | _ => false)) true present)
  have payloads := c.semanticPayloads_fromAlias c written value h
    (c.field_fromLocated row located (fun r => r.row.grammar.references.filterMap fun link =>
      match link with | .alias n .. => some n | _ => none) _ aliases)
    (c.field_fromLocated row located (fun r => r.row.value.getD []) _ noDirect)
    (c.field_fromLocated row located (fun r => r.row.names.contains written) _ named) resolved
  exact (c.objectReference_fromPayload value
    (c.field_fromLocated row located (fun r => r.row.grammar.references.filterMap fun link =>
      match link with | .exported term => some term | _ => none) _ noTerms) payloads bearing).trans reference

/-- Coordinate projection of a checked batch cursor. No source-record
proof, literal payload or registry normalization is involved. -/
theorem Index.CheckedSparseRows.cursorAt_id {index : Index Label Bindings} {ids : List Nat}
    (rows : index.CheckedSparseRows ids) {E : Type} {db : Registry E} {key : ProvisionId}
    (s : Selected db key) (same : s.record.tree.index = index)
    (position id : Nat) (node : Occurrence Label Bindings)
    (coordinate : ids[position]? = some id) (actual : rows.val[position]? = some node) :
    (rows.cursorAt s same position id node coordinate actual).id = id := rfl

/-- The actual selected index gives injective occurrence coordinates
also for optional and ordered repeated participants. -/
theorem Cursor.options_eq_of_ids {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} {left right : Option (Cursor s)}
    (same : left.map (·.id) = right.map (·.id)) : left = right := by
  cases left with
  | none => cases right <;> simp_all
  | some a =>
    cases right with
    | none => simp at same
    | some b =>
      exact congrArg some (a.eq_of_id b (Option.some.inj same))

/-- A locally checked named row, prior to attachment to its selected registry.
This is proof data for the existing Hit reader, not a legal model. -/
structure RawNamedPoint (record : Record Label Bindings) (name : Lean.Name) where
  id : Nat
  node : Occurrence Label Bindings
  bound : record.tree.index.named[name]? = some id
  located : record.tree.index.nodes[id]? = some node

def rawNamedPoint (record : Record Label Bindings) (name : Lean.Name)
    (present : (record.tree.index.named[name]?).isSome = true)
    (located : (record.tree.index.nodes[(record.tree.index.named[name]?).get present]?).isSome = true) :
    RawNamedPoint record name :=
  ⟨_,_,(Option.some_get present).symm,(Option.some_get located).symm⟩

/-- Reuse one checked named-coordinate roster and its exact sparse rows.
The existing named point retains both ordinary source-index equalities;
neither a caller-provided coordinate nor a foreign row can substitute. -/
def RawNamedPoint.fromReceipts (record : Record Label Bindings) (names : List Lean.Name)
    (coordinates : CheckedCoordinates (names.mapM (fun name => record.tree.index.named[name]?)))
    (rows : record.tree.index.CheckedSparseRows coordinates.val)
    (i : Nat) (name : Lean.Name) (nameAt : names[i]? = some name)
    (present : (coordinates.val[i]?).isSome = true)
    (ready : (rows.val[i]?).isSome = true) : RawNamedPoint record name := by
  let id := (coordinates.val[i]?).get present
  let node := (rows.val[i]?).get ready
  have coordinate : coordinates.val[i]? = some id := (Option.some_get present).symm
  have located : rows.val[i]? = some node := (Option.some_get ready).symm
  have bound := CheckedCoordinates.lookupAt names
    (fun name => record.tree.index.named[name]?) coordinates i
  rw [nameAt] at bound
  exact ⟨id,node,bound.trans coordinate,rows.locatedAt i id node coordinate located⟩

def RawNamedPoint.attach {E : Type} {db : Registry E} {key : ProvisionId}
    {record : Record Label Bindings} {name : Lean.Name} (p : RawNamedPoint record name)
    (s : Selected db key) (recorded : s.record = record) : Hit s name :=
  ⟨p.id,p.node,by rw [recorded]; exact p.bound,by rw [recorded]; exact p.located⟩

theorem RawNamedPoint.certified {E : Type} {db : Registry E} {key : ProvisionId}
    {record : Record Label Bindings} {name : Lean.Name} (p : RawNamedPoint record name)
    (s : Selected db key) (recorded : s.record = record) :
    ∃ hit, query s name = .ok hit ∧ hit = p.attach s recorded :=
  ⟨p.attach s recorded,(p.attach s recorded).query_exact,rfl⟩

/-- Named lookup and the actual selected node agree with this same checked local row. -/
theorem RawNamedPoint.hitExact {E : Type} {db : Registry E} {key : ProvisionId}
    {record : Record Label Bindings} {name : Lean.Name} (p : RawNamedPoint record name)
    {s : Selected db key} (recorded : s.record = record) (hit : Hit s name) :
    hit.id = p.id ∧ hit.node = p.node := by
  have bound := hit.bound
  rw [recorded,p.bound] at bound
  have identity := (Option.some.inj bound).symm
  have located := hit.located
  rw [recorded,identity,p.located] at located
  exact ⟨identity,(Option.some.inj located).symm⟩

theorem Cursor.parentFromIndex {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (index : Index Label Bindings) (same : s.record.tree.index = index)
    (child parent : Cursor s)
    (actual : ParentColumn.at? index.parents child.id = some parent.id) :
    child.parent? = some parent := by
  apply child.parent_fromExact parent
  rw [same]
  exact actual

theorem Cursor.parentAbsentFromIndex {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (index : Index Label Bindings) (same : s.record.tree.index = index)
    (child : Cursor s) (actual : ParentColumn.at? index.parents child.id = none) :
    child.parent? = none := by
  have absent : ParentColumn.at? s.record.tree.index.parents child.id = none := by
    rw [same]
    exact actual
  simp [Cursor.parent?,absent,bind,Option.bind]

-- Abstract original-reader consequences, shared by proof generation.
theorem Cursor.annotationAbsent {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (c : Cursor s) (absent : c.node.row.value.isSome = false)
    (aliases : (c.node.row.grammar.references.any fun link => match link with
      | .alias .. => true | _ => false) = false) : c.annotatedModal = false := by
  simp [Cursor.annotatedModal,absent]
  intro link member present
  have excluded := List.any_eq_false.mp aliases link member
  cases link <;> first | exact False.elim (excluded rfl) | cases present

theorem Cursor.annotationFromModality {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (c : Cursor s) (kind : NKind)
    (declared : c.node.row.value.isSome = true) (modal : c.modality = some kind) :
    c.annotatedModal = true := by simp [Cursor.annotatedModal,declared,modal]

theorem Cursor.annotationFromNoMeaning {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (c : Cursor s) (value : SourcePayloadBinding)
    (resolved : c.semanticPayloads = .ok [value]) (noMeaning : value.meaning = none) :
    c.annotatedModal = false := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  have noModal : c.modality = none := by
    simp [Cursor.modality,Cursor.binding,Cursor.bound,resolved,noMeaning,
      Except.toOption,pureOk,bind,Except.bind,Option.bind]
  simp [Cursor.annotatedModal,noModal]

theorem Cursor.auxiliaryAbsentFromCategory {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (c : Cursor s) (category : c.node.row.grammar.category ≠ .lex .AUX)
    (dependency : c.node.row.grammar.dependency = none) : c.localAuxiliaryModal = false := by
  simp [Cursor.localAuxiliaryModal,category,dependency]

theorem Cursor.auxiliaryAbsentFromKnownCategory {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (c : Cursor s) (category : PhraseStructure.Cat)
    (actual : c.node.row.grammar.category = category) (notAux : category ≠ .lex .AUX)
    (dependency : c.node.row.grammar.dependency = none) : c.localAuxiliaryModal = false :=
  c.auxiliaryAbsentFromCategory (fun h => notAux (actual.symm.trans h)) dependency

end CnLaw.Syntax.Static

namespace CnLaw.Syntax.Static
open Lean Lean.Meta Lean.Elab Lean.Elab.Term

-- All generated terms are ordinary applications of the same checked
-- cursor and original source-reader lemmas. This helper is proof tooling,
-- not an executable legal evaluator.
/-- Authenticate one literal row projection through the existing selected
cursor's located proof. This does not run a source reader. -/
def sourceFieldReceipt (cursor node : Expr) (field : Syntax) (expected : Expr) :
    TermElabM Expr := do
  let projectionType := Expr.forallE `row (← inferType node) (← inferType expected) .default
  let projection ← elabTermEnsuringType field (some projectionType)
  Term.synthesizeSyntheticMVarsNoPostponing
  let projection ← instantiateMVars projection
  let located ← mkAppM ``Cursor.located #[cursor]
  let actual ← mkEqRefl expected
  mkAppM ``Cursor.field_fromLocated #[cursor,node,located,projection,expected,actual]

private def findSourceCursor (points : List (Nat × Expr)) (id : Nat) : TermElabM Expr := do
  let some found := points.find? (fun point => point.1 == id) |
    throwError "missing checked source occurrence {id}"
  return found.2

/-- Proof tooling: one closed sparse roster is materialized from the
original index and each cursor is hydrated from that same checked
roster. Return values are metaprogram expressions, not a new source model.
The final theorem checks the original source and every emitted proof. -/
meta unsafe def sourceCursorRoster (index ids selected same : Expr) :
    TermElabM (List (Nat × Occurrence Label Bindings × Expr)) := do
  let index ← instantiateMVars index
  let ids ← instantiateMVars ids
  if index.hasFVar || ids.hasFVar || index.hasMVar || ids.hasMVar then
    throwError "sparse witness requires a closed actual index and coordinate list"
  let actualIds ← evalExpr (List Nat) (toTypeExpr (List Nat)) ids
  let literalIds := toExpr actualIds
  -- As in the original predicate/quantity discovery, hydrate only the
  -- literal coordinate roster. The caller's closed expression is proved
  -- equal once, not unfolded during every cursorAt argument unification.
  let (rows,witness) ← checkedSparseRowsExpr index literalIds
  let witness ← if ids == literalIds then pure witness else do
    let coordinateType ← mkEq ids literalIds
    let checked ← Term.withoutErrToSorry <|
      elabTermEnsuringType (← `(by decide +kernel)) (some coordinateType)
    Term.synthesizeSyntheticMVarsNoPostponing
    let checked ← instantiateMVars checked
    if checked.hasMVar || checked.hasSorry then throwError "unproved original sparse coordinate roster"
    -- Keep that equality as a checked application argument. The witness
    -- type stays literal; an incorrect evaluator result cannot be accepted.
    let guarded ← withLocalDeclD `originalCoordinates coordinateType fun equality =>
      mkLambdaFVars #[equality] witness (usedOnly := false)
    pure (mkApp guarded checked)
  unless rows.length == actualIds.length && decide actualIds.Nodup do
    throwError "invalid checked source coordinate roster"
  let mut points := []
  for ((id,row),position) in (actualIds.zip rows).zipIdx do
    let coordinate ← mkEqRefl (toExpr (some id))
    let actual ← mkEqRefl (toExpr (some row))
    let cursor ← mkAppM ``Index.CheckedSparseRows.cursorAt
      #[witness,selected,same,toExpr position,toExpr id,toExpr row,coordinate,actual]
    points := (id,row,cursor) :: points
  return points.reverse

-- A single checked map projection authenticates every selected parent
-- column coordinate. No large index term is normalized per source cursor.
private theorem mapReceiptAt {A B : Type} (read : A → B)
    (ids : List A) (rows : List B) (checked : ids.map read = rows)
    (position : Nat) (id : A) (value : B)
    (coordinate : ids[position]? = some id) (actual : rows[position]? = some value) :
    read id = value := by
  have located := congrArg (fun entries : List B => entries[position]?) checked
  rw [List.getElem?_map,coordinate,actual] at located
  exact Option.some.inj located

-- Normalize the original role reader's singleton filter only after
-- checking its actual selected payload and the consumer's actual filter.
private theorem roleReceiptAccepted {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (c : Cursor s) (role : UD.DepRel)
    (accept : SourceAtomicMeaning → Bool) (value : SourcePayloadBinding)
    (read : Cursor.roleMeaningsIn [c] role accept =
      .ok (([value].filter (fun binding => binding.meaning.any accept)).map
        (fun binding => (c,binding))))
    (actual : value.meaning.any accept = true) :
    Cursor.roleMeaningsIn [c] role accept = .ok [(c,value)] := by
  simpa [actual] using read

private theorem roleReceiptRejected {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (c : Cursor s) (role : UD.DepRel)
    (accept : SourceAtomicMeaning → Bool) (value : SourcePayloadBinding)
    (read : Cursor.roleMeaningsIn [c] role accept =
      .ok (([value].filter (fun binding => binding.meaning.any accept)).map
        (fun binding => (c,binding))))
    (actual : value.meaning.any accept = false) :
    Cursor.roleMeaningsIn [c] role accept = .ok [] := by
  simpa [actual] using read

/-- Proof tooling for direct source geometry and locally declared
payloads, retaining the original reader. Unsupported aliases, missing
role evidence or unlocated children do not become default facts. The
role filter is provided by the original consumer's proof schema. -/
meta unsafe def sourceGeometryReceipts (index same : Expr)
    (rows : List (Nat × Occurrence Label Bindings × Expr)) (accept : Expr) :
    TermElabM (Array Expr) := do
  let points := rows.map fun (id,_,cursor) => (id,cursor)
  let mut facts : Array Expr := #[]
  let parentProjection ← withLocalDeclD `coordinate (toTypeExpr Nat) fun id => do
    let column ← mkAppM ``Index.parents #[index]
    mkLambdaFVars #[id] (← mkAppM ``ParentColumn.at? #[column,id])
  let coordinates := toExpr (points.map (·.1))
  let parentQuery ← mkAppM ``List.map #[parentProjection,coordinates]
  let parents ← evalExpr (List (Option Nat)) (toTypeExpr (List (Option Nat))) parentQuery
  unless parents.length == rows.length do throwError "missing original parent geometry"
  let parentRows := toExpr parents
  let parentType ← mkEq parentQuery parentRows
  let parentExact ← elabTermEnsuringType (← `(by decide +kernel)) (some parentType)
  Term.synthesizeSyntheticMVarsNoPostponing
  let parentExact ← instantiateMVars parentExact
  for (((id,row,cursor),actualParent),position) in (rows.zip parents).zipIdx do
    let parentRead ← mkAppM ``mapReceiptAt
      #[parentProjection,coordinates,parentRows,parentExact,toExpr position,toExpr id,toExpr actualParent,
        ← mkEqRefl (toExpr (some id)),← mkEqRefl (toExpr (some actualParent))]
    let node := toExpr row
    let category ← sourceFieldReceipt cursor node
      (← `(fun r : Occurrence Label Bindings => r.row.grammar.category)) (toExpr row.row.grammar.category)
    let dependency ← sourceFieldReceipt cursor node
      (← `(fun r : Occurrence Label Bindings => r.row.grammar.dependency)) (toExpr row.row.grammar.dependency)
    let adjunction ← sourceFieldReceipt cursor node
      (← `(fun r : Occurrence Label Bindings => r.row.grammar.adjunction)) (toExpr row.row.grammar.adjunction)
    let controller ← sourceFieldReceipt cursor node
      (← `(fun r : Occurrence Label Bindings => r.row.grammar.details.controlledSubjectFrom))
      (toExpr row.row.grammar.details.controlledSubjectFrom)
    let terminal ← sourceFieldReceipt cursor node
      (← `(fun r : Occurrence Label Bindings => r.children)) (toExpr row.children)
    let declared ← sourceFieldReceipt cursor node
      (← `(fun r : Occurrence Label Bindings => r.row.value.isSome)) (toExpr row.row.value.isSome)
    facts := facts ++ #[category,dependency,adjunction,controller,terminal,declared]
    let aliases := row.row.grammar.references.filterMap fun link => match link with
      | .alias name _ _ => some name | _ => none
    let aliasProof ← sourceFieldReceipt cursor node
      (← `(fun r : Occurrence Label Bindings => r.row.grammar.references.filterMap
        fun link => match link with | .alias name _ _ => some name | _ => none)) (toExpr aliases)
    facts := facts.push aliasProof
    -- Only use children which actually occupy the certified roster.
    if row.children.all (fun child => points.any (fun p => p.1 == child)) then
      let children ← row.children.mapM (findSourceCursor points)
      let cursorType ← inferType cursor
      let childrenExpr ← mkListLit cursorType children
      let exactChildren ← mkEqRefl (toExpr row.children)
      let checked ← mkAppM ``Cursor.children_fromExact #[cursor,childrenExpr,exactChildren]
      facts := facts.push checked
    if let some parent := actualParent then
      if points.any (fun p => p.1 == parent) then
        let parentCursor ← findSourceCursor points parent
        let checked ← mkAppM ``Cursor.parentFromIndex
          #[index,same,cursor,parentCursor,parentRead]
        facts := facts.push checked
    else
      let checked ← mkAppM ``Cursor.parentAbsentFromIndex
        #[index,same,cursor,parentRead]
      facts := facts.push checked
    if aliases.isEmpty then
      match row.row.value with
      | none =>
        let absentAliases ← sourceFieldReceipt cursor node
          (← `(fun r : Occurrence Label Bindings => r.row.grammar.references.any
            fun link => match link with | .alias .. => true | _ => false)) (toExpr false)
        facts := facts.push (← mkAppM ``Cursor.annotationAbsent #[cursor,declared,absentAliases])
      | some [value] =>
        let direct ← sourceFieldReceipt cursor node
          (← `(fun r : Occurrence Label Bindings => r.row.value)) (toExpr (some [value]))
        let head ← mkAppM ``Cursor.head_fromDirect #[cursor,declared]
        let payload ← mkAppM ``Cursor.semanticPayloads_fromDirect
          #[cursor,cursor,toExpr value,head,aliasProof,direct]
        facts := facts ++ #[direct,payload]
        match value.meaning with
        | some (.modality kind) =>
          let modal ← mkAppM ``Cursor.modality_fromDirectPayload
            #[cursor,toExpr value,toExpr kind,aliasProof,direct,← mkEqRefl (toExpr value.meaning)]
          facts := facts ++ #[modal,← mkAppM ``Cursor.annotationFromModality #[cursor,toExpr kind,declared,modal]]
        | none =>
          facts := facts.push (← mkAppM ``Cursor.annotationFromNoMeaning
            #[cursor,toExpr value,payload,← mkEqRefl (toExpr value.meaning)])
        | _ => pure ()
        if row.children.isEmpty then
          if let some role := row.row.grammar.dependency then
            let receipt ← mkAppM ``Cursor.roleMeaningsIn_directLeaf
              #[cursor,toExpr role,accept,toExpr value,dependency,terminal,declared,payload]
            facts := facts.push receipt
            if !accept.hasFVar && !accept.hasMVar then
              let accepted ← mkAppM ``Option.any #[accept,toExpr value.meaning]
              let answer ← evalExpr Bool (toTypeExpr Bool) accepted
              let equation ← mkEq accepted (toExpr answer)
              let checked ← elabTermEnsuringType (← `(by decide +kernel)) (some equation)
              Term.synthesizeSyntheticMVarsNoPostponing
              let proof ← mkAppM (if answer then ``roleReceiptAccepted else ``roleReceiptRejected)
                #[cursor,toExpr role,accept,toExpr value,receipt,← instantiateMVars checked]
              facts := facts.push proof
      | _ => pure ()
    if row.row.grammar.dependency.isNone && row.row.grammar.category != .lex .AUX then
      let neq ← elabTermEnsuringType (← `(by decide +kernel))
        (some (← mkAppM ``Ne #[toExpr row.row.grammar.category,toExpr (PhraseStructure.Cat.lex .AUX)]))
      -- Prove the inequality for the selected field using the checked
      -- category equality, not a second semantic classifier.
      let h ← mkAppM ``Cursor.auxiliaryAbsentFromKnownCategory
        #[cursor,toExpr row.row.grammar.category,category,neq,dependency]
      facts := facts.push h
  return facts

end CnLaw.Syntax.Static

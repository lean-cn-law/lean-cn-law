import CnLaw.Kernel.Syntax.Static
import Std.Data.TreeMap.Lemmas

/-! A sentence changes only at its own structural cuts. Chronological
selection remains with Edition.WindowIndex. An ordinal is never a time. -/
namespace CnLaw.Syntax.Static

variable {G V E : Type}

/-- Pop the original arity, suppress a whole inactive branch, and
recompute its direct arity from surviving children. The output stack
counts visible postorder rows in each original subtree. -/
def realize (plan : List (TimedRow G V)) (ordinal : Nat) :
    Except Failure (Program G V) := do
  let mut stack : List Nat := []
  let mut rows : List (Except Failure (Row G V)) := []
  for entry in plan do
    let n := match entry.row.shape with
      | .token _ => 0
      | .branch count => count
    let children := stack.take n
    if children.length != n || entry.row.shape == .branch 0 then throw .invalidTree
    let rest := stack.drop n
    let size := children.sum
    if !entry.window.all (·.contains ordinal) || (n > 0 && size == 0) then
      rows := rows.drop size
      stack := 0 :: rest
    else
      let grammar : Except Failure G := match entry.labels.filter (fun p => p.1.contains ordinal) with
        | [] => if entry.requireLabel then throw .missingEvidence else pure entry.row.grammar
        | [(_, g)] => pure g
        | _ => throw .conflict
      let shape := if n == 0 then entry.row.shape else .branch (children.countP (· != 0))
      rows := (grammar.map fun g => { entry.row with shape, grammar := g }) :: rows
      stack := (size + 1) :: rest
  let [size] := stack | throw .invalidTree
  if size == 0 then throw .absent
  -- Check labels only on rows surviving every ancestor window.
  rows.reverse.mapM id

/-- One delayed preparation per change boundary, even if the governing
instrument has thousands of unrelated amendments. -/
structure Changes (E G V : Type) where
  private mk ::
  domain : Edition.EditionOrdinals E
  private cuts : Std.TreeMap Nat (Thunk (Except Failure (Prepared G V)))

def Changes.size (changes : Changes E G V) : Nat := changes.cuts.size

private def prepareAt (plan : List (TimedRow G V)) (ordinal : Nat) :
    Except Failure (Prepared G V) := do
  let some tree := certify (← realize plan ordinal) | throw .invalidTree
  return tree

def changes (domain : Edition.EditionOrdinals E) (plan : List (TimedRow G V))
    (scope : Option Interval := none) :
    Except Failure (Changes E G V) := do
  if domain.size == 0 then throw .missingEvidence
  if plan.isEmpty then throw .invalidTree
  let mut bounds : Std.TreeSet Nat := ({} : Std.TreeSet Nat).insert 0
  if let some window := scope then
    if window.last >= domain.size || window.first > window.last then throw .invalidTree
    bounds := bounds.insert window.first
    if window.last + 1 < domain.size then bounds := bounds.insert (window.last + 1)
  for entry in plan do
    for w in entry.window.toList ++ entry.labels.map Prod.fst do
      if w.last >= domain.size || w.first > w.last then throw .invalidTree
      bounds := bounds.insert w.first
      if w.last + 1 < domain.size then bounds := bounds.insert (w.last + 1)
  let mut cuts := ({} : Std.TreeMap Nat (Thunk (Except Failure (Prepared G V))))
  for bound in bounds.toList do
    if scope.all (·.contains bound) then
      cuts := cuts.insert bound (Thunk.mk fun _ => prepareAt plan bound)
    else
      cuts := cuts.insert bound (Thunk.mk fun _ => .error .absent)
  return ⟨domain, cuts⟩

/-- The cut identifier is local to this sentence plan, never a legal edition. -/
def Changes.segmentAt (changes : Changes E G V) (edition : E) : Except Failure (Nat × Prepared G V) := do
  let some ordinal := changes.domain.ordinal? edition | throw .missingEvidence
  let some (first, tree) := changes.cuts.getEntryLE? ordinal | throw .missingEvidence
  return (first, ← tree.get)

/-- Read the same cut index without forcing the prepared tree. -/
def Changes.segmentStart (changes : Changes E G V) (edition : E) : Except Failure Nat := do
  let some ordinal := changes.domain.ordinal? edition | throw .missingEvidence
  let some (first, _) := changes.cuts.getEntryLE? ordinal | throw .missingEvidence
  return first

def Changes.treeAt (changes : Changes E G V) (edition : E) : Except Failure (Prepared G V) :=
  (changes.segmentAt edition).map Prod.snd

/-- Structural audit forces every cut. Explicit absence is allowed here;
audit of the actual claimed coverage separately checks the registered sites. -/
def Changes.audit (changes : Changes E G V) : Except Failure Unit := do
  for (_, prepared) in changes.cuts.toList do
    match prepared.get with
    | .ok _ | .error .absent => pure ()
    | .error e => throw e

/-- The key table is built once. Looking up a sentence forces only its
own change index and the active structural segment. The attached position
is read independently on every edition, even when text is unchanged. -/
structure Entry (E G V : Type) where
  identity : ProvisionId
  plan : Thunk (Except Failure (Changes E G V))
  declared : E → Except Failure Site

/-- The original registration loop, factored without changing order,
error precedence, or data structure. The explicit ForInStep is the
existing do-for elaboration; only yielding the updated map continues. -/
def checkedIndex {A : Type} (key : A → String)
    (table : Std.TreeMap String A) (entries : List A) :
    Except Failure (Std.TreeMap String A) :=
  forIn entries table fun first current =>
    if (key first).isEmpty then .error .wrongSource
    else if current.contains (key first) then .error .conflict
    else .ok (.yield (current.insert (key first) first))

theorem checkedIndex_cons {A : Type} (key : A → String)
    (table : Std.TreeMap String A) (first : A) (rest : List A) :
    checkedIndex key table (first :: rest) =
      if (key first).isEmpty then .error .wrongSource
      else if table.contains (key first) then .error .conflict
      else checkedIndex key (table.insert (key first) first) rest := by
  simp only [checkedIndex, List.forIn_cons]
  by_cases empty : (key first).isEmpty
  · simp only [ite_eq_left empty] <;> rfl
  · simp only [ite_eq_right empty]
    by_cases occupied : table.contains (key first)
    · simp only [ite_eq_left occupied] <;> rfl
    · simp only [ite_eq_right occupied] <;> rfl

theorem checkedIndex_lookupExisting {A : Type} (key : A → String)
    (entries : List A) {table result : Std.TreeMap String A} {k : String} {v : A}
    (built : checkedIndex key table entries = .ok result)
    (old : table[k]? = some v) : result[k]? = some v := by
  induction entries generalizing table with
  | nil =>
    change Except.ok table = Except.ok result at built
    cases built
    exact old
  | cons first rest ih =>
    by_cases empty : (key first).isEmpty
    · simp [checkedIndex_cons, empty] at built
    by_cases occupied : table.contains (key first)
    · simp [checkedIndex_cons, empty, occupied] at built
    simp only [checkedIndex_cons, ite_eq_right empty, ite_eq_right occupied] at built
    apply ih built
    rw [Std.TreeMap.getElem?_insert]
    by_cases equal : compare (key first) k = .eq
    · have same : key first = k := Std.LawfulEqOrd.compare_eq_iff_eq.mp equal
      have conflict : table.contains (key first) := by
        rw [same, Std.TreeMap.contains_eq_isSome_getElem?, old]
        rfl
      exact False.elim (occupied conflict)
    · simp [equal, old]

theorem checkedIndex_lookupNew {A : Type} (key : A → String)
    (entries : List A) {table result : Std.TreeMap String A} {v : A}
    (built : checkedIndex key table entries = .ok result) (member : v ∈ entries) :
    result[key v]? = some v := by
  induction entries generalizing table with
  | nil => simp at member
  | cons first rest ih =>
    by_cases empty : (key first).isEmpty
    · simp [checkedIndex_cons, empty] at built
    by_cases occupied : table.contains (key first)
    · simp [checkedIndex_cons, empty, occupied] at built
    simp only [checkedIndex_cons, ite_eq_right empty, ite_eq_right occupied] at built
    rcases List.mem_cons.mp member with same | later
    · subst v
      exact checkedIndex_lookupExisting key rest built Std.TreeMap.getElem?_insert_self
    · exact ih built later

theorem checkedIndex_lookupAbsent {A : Type} (key : A → String)
    (entries : List A) {table result : Std.TreeMap String A} {k : String}
    (built : checkedIndex key table entries = .ok result)
    (old : table[k]? = none) (absent : k ∉ entries.map key) :
    result[k]? = none := by
  induction entries generalizing table with
  | nil =>
    change Except.ok table = Except.ok result at built
    cases built
    exact old
  | cons first rest ih =>
    by_cases empty : (key first).isEmpty
    · simp [checkedIndex_cons, empty] at built
    by_cases occupied : table.contains (key first)
    · simp [checkedIndex_cons, empty, occupied] at built
    simp only [checkedIndex_cons, ite_eq_right empty, ite_eq_right occupied] at built
    have firstNot : key first ≠ k := by
      intro same
      apply absent
      simp [same]
    have restNot : k ∉ rest.map key := by
      intro member
      apply absent
      simp [member]
    apply ih built _ restNot
    rw [Std.TreeMap.getElem?_insert]
    have neCmp : compare (key first) k ≠ .eq :=
      fun equal => firstNot (Std.LawfulEqOrd.compare_eq_iff_eq.mp equal)
    simp [neCmp, old]

theorem checkedIndex_complete {A : Type} (key : A → String)
    (entries : List A) (table : Std.TreeMap String A)
    (unique : (entries.map key).Nodup)
    (nonempty : ∀ x ∈ entries, ¬ (key x).isEmpty)
    (free : ∀ x ∈ entries, table[key x]? = none) :
    ∃ result, checkedIndex key table entries = .ok result := by
  induction entries generalizing table with
  | nil => exact ⟨table, rfl⟩
  | cons first rest ih =>
    have noEmpty := nonempty first (List.mem_cons_self)
    have noFirst : ¬ table.contains (key first) := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?, free first (List.mem_cons_self)]
      simp
    have distinct := List.nodup_cons.mp (by simpa using unique : (key first :: rest.map key).Nodup)
    have laterFree : ∀ x ∈ rest, (table.insert (key first) first)[key x]? = none := by
      intro x member
      have ne : key first ≠ key x := by
        intro same
        apply distinct.1
        rw [same]
        exact List.mem_map.mpr ⟨x, member, rfl⟩
      rw [Std.TreeMap.getElem?_insert]
      have neCmp : compare (key first) (key x) ≠ .eq :=
        fun equal => ne (Std.LawfulEqOrd.compare_eq_iff_eq.mp equal)
      simp [neCmp, free x (List.mem_cons_of_mem _ member)]
    obtain ⟨result, built⟩ := ih (table.insert (key first) first) distinct.2
      (fun x member => nonempty x (List.mem_cons_of_mem _ member)) laterFree
    exact ⟨result, by simp [checkedIndex_cons, noEmpty, noFirst, built]⟩

/-- The exact ForIn step also establishes compositional registration: building
a prefix first and then a suffix has the same result, including first error. -/
theorem checkedIndex_append {A : Type} (key : A → String)
    (table : Std.TreeMap String A) (first rest : List A) :
    checkedIndex key table (first ++ rest) =
      (checkedIndex key table first >>= fun next => checkedIndex key next rest) := by
  induction first generalizing table with
  | nil => simp [checkedIndex]
  | cons x xs ih =>
    simp only [List.cons_append, checkedIndex_cons]
    by_cases empty : (key x).isEmpty
    · simp [empty] <;> rfl
    · by_cases occupied : table.contains (key x)
      · simp [empty, occupied] <;> rfl
      · simp [empty, occupied, ih] <;> rfl

/-- Keep only one article's local list at a time. The proof exposes a flat
specification, not an additional runtime whole-instrument list. -/
def checkedIndexGroups {A B : Type} (key : A → String) (members : B → List A)
    (table : Std.TreeMap String A) (groups : List B) :
    Except Failure (Std.TreeMap String A) :=
  groups.foldlM (fun next group => checkedIndex key next (members group)) table

theorem checkedIndexGroups_flatMap {A B : Type} (key : A → String)
    (members : B → List A) (table : Std.TreeMap String A) (groups : List B) :
    checkedIndexGroups key members table groups = checkedIndex key table (groups.flatMap members) := by
  induction groups generalizing table with
  | nil => rfl
  | cons first rest ih =>
    simp only [checkedIndexGroups, List.foldlM_cons, List.flatMap_cons, checkedIndex_append]
    congr 1
    funext next
    exact ih next


/-- The local source reader is shared by the archive and its lookup proof.
It performs precisely the existing declared-address and active-cut reads. -/
def Entry.read (entry : Entry E G V) (edition : E) : Except Failure (Record G V) := do
  let site ← entry.declared edition
  let changes ← entry.plan.get
  let tree ← changes.treeAt edition
  return ⟨site, tree⟩

private def archiveFromIndex (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (table : Std.TreeMap String (Entry E G V)) : Archive E G V :=
  {reference, corpus, targets
   segmentStart := fun key edition => do
     let some entry := table[key.key]? | throw .absent
     discard <| entry.declared edition
     (← entry.plan.get).segmentStart edition
   record := fun key edition => do
     let some entry := table[key.key]? | throw .absent
     entry.read edition}

def register (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (entries : List (Entry E G V))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name) := fun _ _ _ => []) :
    Except Failure (Archive E G V) := do
  let table ← checkedIndex (·.identity.key) {} entries
  return archiveFromIndex reference corpus targets table

/-- Successful registration preserves its exact target callback. This
proof does not infer a target from its spelling or source identity. -/
theorem register_targets_exact (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (entries : List (Entry E G V)) (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (db : Archive E G V) (built : register reference corpus entries targets = .ok db) :
    db.targets = targets := by
  unfold register at built
  cases indexed : checkedIndex (·.identity.key) {} entries with
  | error issue => simp [indexed,bind,Except.bind] at built
  | ok table =>
    simp [indexed,bind,Except.bind] at built
    change Except.ok (archiveFromIndex reference corpus targets table) = .ok db at built
    have same := Except.ok.inj built
    subst db
    rfl

/-- Registration succeeds for nonempty distinct entry keys, and its actual
record reader is exactly the authorized local entry reader. Proofs use this
lookup theorem rather than repeatedly reducing the complete registry. -/
theorem register_lookup (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (entries : List (Entry E G V))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (unique : (entries.map (·.identity.key)).Nodup)
    (nonempty : ∀ entry ∈ entries, ¬ entry.identity.key.isEmpty) :
    ∃ db, register reference corpus entries targets = .ok db ∧
      db.reference = reference ∧ db.corpus = corpus ∧ db.targets = targets ∧
      (∀ entry ∈ entries, ∀ edition,
        db.record entry.identity edition = entry.read edition) ∧
      (∀ k : ProvisionId, k.key ∉ entries.map (·.identity.key) →
        ∀ edition, db.record k edition = .error .absent) := by
  obtain ⟨table, built⟩ := checkedIndex_complete (·.identity.key) entries {} unique nonempty
    (fun _ _ => Std.TreeMap.getElem?_emptyc)
  refine ⟨archiveFromIndex reference corpus targets table, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · simp [register, built] <;> rfl
  · intro entry member edition
    have found := checkedIndex_lookupNew (·.identity.key) entries built member
    simp [archiveFromIndex, found]
  · intro k absent edition
    have missing := checkedIndex_lookupAbsent (·.identity.key) entries built
      Std.TreeMap.getElem?_emptyc absent
    simp [archiveFromIndex, missing] <;> rfl

-- Recognize precisely the same plain identifier components as before.
private def plainSourceComponent (s : String) : Bool :=
  let cs := s.toList
  cs.head?.any (·.isAlpha) && cs.all (fun c => c.isAlphanum || c == '_')

private def plainSourceSymbol : Lean.Name → Option String
  | .str .anonymous s => if plainSourceComponent s then some s else none
  | .str p s => do
    guard (plainSourceComponent s)
    let prefixName ← plainSourceSymbol p
    return prefixName ++ "." ++ s
  | _ => none

/-- Legal keys use the printed source symbol, never the Lean namespace.
Plain hierarchical identifiers also need no pretty-printer or escaping.
Keep their serialization transparent for closed kernel source witnesses,
and retain the original escaped representation for all other names. -/
private def sourceSymbol (n : Lean.Name) : String :=
  match plainSourceSymbol n with
  | some text => text
  | none => n.toString

def Article.key (a : Article E G V) (owner : Lean.Name) : ProvisionId :=
  let localId := sourceSymbol a.name
  ⟨s!"{a.instrument.length}:{a.instrument}{localId.length}:{localId}{sourceSymbol owner}"⟩

/-- A generated provision key has mandatory length-prefix separators,
regardless of the source's logical spelling. -/
theorem Article.key_nonempty (a : Article E G V) (owner : Lean.Name) :
    ¬ (a.key owner).key.isEmpty := by
  intro empty
  have sizeZero := String.isEmpty_iff_utf8ByteSize_eq_zero.mp empty
  simp [Article.key, String.utf8ByteSize_append] at sizeZero <;> omega


/-- A compact reverse address record. The intervals are author declaration
ranges, not copies of every selected version. -/
private structure AddressEntry (E : Type) where
  instrument : String
  number : ArticleId
  address : LawSource.ArticlePosition
  owner : ProvisionId
  domain : Edition.EditionOrdinals E
  scope : Interval

private abbrev AddressIndex (E : Type) := Std.TreeMap String (List (AddressEntry E))

private def addressKey (instrument : String) (number : ArticleId)
    (address : LawSource.ArticlePosition) : String :=
  s!"{instrument.length}:{instrument}{number.key.length}:{number.key}{address.key}"

/-- Sweep the closed interval endpoints. For well-formed disjoint number
and address runs there is at most one active pair per cut. Invalid overlaps
fail closed before constructing the address index, including equal values.
No edition ordinals are enumerated. -/
private def addressRuns (scope : Interval)
    (numbers : List (Interval × ArticleId)) (addresses : List (Interval × LawSource.ArticlePosition)) :
    Except Failure (List (Interval × ArticleId × LawSource.ArticlePosition)) := do
  let mut events : Std.TreeMap Nat (List
    (Sum (Nat × Option ArticleId) (Nat × Option LawSource.ArticlePosition))) := {}
  for ((range,number),id) in numbers.zipIdx do
    let range := scope.intersect range
    if range.first ≤ range.last then
      events := events.insert range.first (.inl (id,some number) :: events.getD range.first [])
      events := events.insert (range.last + 1) (.inl (id,none) :: events.getD (range.last + 1) [])
  for ((range,address),id) in addresses.zipIdx do
    let range := scope.intersect range
    if range.first ≤ range.last then
      events := events.insert range.first (.inr (id,some address) :: events.getD range.first [])
      events := events.insert (range.last + 1) (.inr (id,none) :: events.getD (range.last + 1) [])
  let mut activeNumbers : Std.TreeMap Nat ArticleId := {}
  let mut activeAddresses : Std.TreeMap Nat LawSource.ArticlePosition := {}
  let mut result := []
  let mut cuts := events.toList
  for _ in [:events.size] do
    let (bound,changes) :: rest := cuts | break
    cuts := rest
    for change in changes do
      match change with
      | .inl (id,some number) => activeNumbers := activeNumbers.insert id number
      | .inl (id,none) => activeNumbers := activeNumbers.erase id
      | .inr (id,some address) => activeAddresses := activeAddresses.insert id address
      | .inr (id,none) => activeAddresses := activeAddresses.erase id
    if activeNumbers.size > 1 || activeAddresses.size > 1 then throw .conflict
    let (next,_) :: _ := rest | break
    for (_,number) in activeNumbers.toList do
      for (_,address) in activeAddresses.toList do
        result := (⟨bound,next-1⟩,number,address) :: result
  return result.reverse

/-- The reverse printed-address index depends only on declared address
geometry, never the sentence's annotated token tree. This first-order
projection is also the small input for source-point equality proofs. -/
structure AddressDeclaration (E : Type) where
  instrument : String
  owner : ProvisionId
  domain : Edition.EditionOrdinals E
  scope : Interval
  numbers : List (Interval × ArticleId)
  addresses : List (Interval × LawSource.ArticlePosition)

def addressDeclarations (articles : List (Article E G V)) : List (AddressDeclaration E) :=
  articles.flatMap fun article => article.sentences.map fun sentence =>
    ⟨article.instrument,article.key sentence.owner,article.domain,
      article.scope.intersect sentence.scope,sentence.numbers,sentence.addresses⟩

def AddressDeclaration.runs (declaration : AddressDeclaration E) :
    Except Failure (List (Interval × ArticleId × LawSource.ArticlePosition)) :=
  addressRuns declaration.scope declaration.numbers declaration.addresses

/-- The exact reverse index over the compact declared geometry. Its
lookup retains the original instrument, printed address and ordinal tests. -/
def addressOwnersFromDeclarations (declarations : List (AddressDeclaration E)) :
    Except Failure (E → LawSource.Provision → List ProvisionId) := do
  let mut index : AddressIndex E := {}
  for declaration in declarations do
    for (scope,number,address) in ← declaration.runs do
      let entry : AddressEntry E :=
        ⟨declaration.instrument,number,address,declaration.owner,declaration.domain,scope⟩
      let key := addressKey declaration.instrument number address
      index := index.insert key (entry :: index.getD key [])
  return fun edition provision =>
    match provision.law, LawSource.ArticlePosition.parse? provision.paragraph with
    | .registered instrument, some address =>
      (index.getD (addressKey instrument provision.article address) []).filterMap fun entry =>
        if entry.instrument == instrument && entry.number == provision.article &&
            entry.address == address &&
            (entry.domain.ordinal? edition).any entry.scope.contains then
          some entry.owner
        else none
    | _, _ => []

/-- Index only intersections of actual declaration intervals. Do not
materialize any edition tree or enumerate the edition domain. -/
def addressOwners (articles : List (Article E G V)) :
    Except Failure (E → LawSource.Provision → List ProvisionId) :=
  addressOwnersFromDeclarations (addressDeclarations articles)

/-- Explicit singleton run proof for the same compact index, preserving
every source identity, version and interval check. A missing or competing
run cannot meet the hypothesis. -/
theorem addressOwners_single (declaration : AddressDeclaration E)
    (edition : E) (source : LawSource.Provision) (scope : Interval) (ordinal : Nat)
    (number : ArticleId) (address : LawSource.ArticlePosition)
    (run : declaration.runs = .ok [(scope,number,address)])
    (law : source.law = .registered declaration.instrument)
    (printed : source.article = number)
    (parsed : LawSource.ArticlePosition.parse? source.paragraph = some address)
    (chosen : declaration.domain.ordinal? edition = some ordinal)
    (active : scope.contains ordinal = true)
    (sameNumber : (number == number) = true)
    (sameAddress : (address == address) = true) :
    (addressOwnersFromDeclarations [declaration]).map (fun lookup => lookup edition source) =
      .ok [declaration.owner] := by
  simp [addressOwnersFromDeclarations,run,law,printed,parsed,chosen,active,
    sameNumber,sameAddress,bind,Except.bind,pure,Except.pure,Except.map,
    Std.TreeMap.getD_insert_self]
  <;> rfl

/-- The same reverse index is built on the first authenticated source lookup.
Registration and ordinary term reads do not need it. An invalid address
schedule stays an explicit failure, never an empty result or a new walk. -/
def addressOwnerLookup (articles : List (Article E G V)) :
    E → LawSource.Provision → Except Failure (List ProvisionId) :=
  let index := Thunk.mk fun _ => addressOwners articles
  fun edition provision => index.get.map (fun lookup => lookup edition provision)

/-- Select a named historical edition without making an assertion of
effect at a time. The archive must still identify and verify its source. -/
def Archive.atEdition (db : Archive E G V) (key : ProvisionId) (edition : E) :
    Except Failure (Selected db key) := do
  let some ref := db.reference edition | throw .missingEvidence
  select db key (.unique edition ref)

/-- Named-edition lookup uses the same registered-source success theorem. -/
theorem Archive.atEdition_fromRecord (db : Archive E G V) (key : ProvisionId)
    (edition : E) (ref : Edition.Reference) (record : Record G V)
    (identified : db.reference edition = some ref)
    (registered : db.record key edition = .ok record)
    (verified : verify db key ref record = true) :
    db.atEdition key edition =
      .ok (⟨edition,ref,record,identified,registered,verified⟩ : Selected db key) := by
  simp only [Archive.atEdition, identified]
  exact select_unique_fromRecord db key edition ref record identified registered verified

/-- Package an already verified record with its independently proved exact
source lookup. Keeping the record abstract avoids concrete archive reduction
when checking the dependent projection equalities. -/
theorem Archive.selectedPoint_fromRecord (db : Archive E G V) (key : ProvisionId)
    (edition : E) (ref : Edition.Reference) (record : Record G V)
    (identified : db.reference edition = some ref)
    (registered : db.record key edition = .ok record)
    (verified : verify db key ref record = true)
    (exactSource : db.exactSource (.unique edition ref) record.site.source = .ok record.site) :
    ∃ s : Selected db key, db.atEdition key edition = .ok s ∧
      s.record = record ∧ s.edition = edition ∧ s.ref = ref ∧
      db.exactSource (.unique s.edition s.ref) s.record.site.source = .ok s.record.site :=
  ⟨⟨edition,ref,record,identified,registered,verified⟩,
    Archive.atEdition_fromRecord db key edition ref record identified registered verified,
    rfl,rfl,rfl,exactSource⟩

private def choose {α : Type} (values : List (Interval × α)) (i : Nat) : Except Failure α :=
  match values.filter (·.1.contains i) with
  | [] => .error .absent
  | [(_, x)] => .ok x
  | _ => .error .conflict

/-- Audit the tree only within its declared life. Earlier editions of
the same instrument need not assign item numbers to a future sentence. -/
def Article.plan (a : Article E G V) (s : Sentence G V) : Except Failure (Changes E G V) := do
  if a.scope.last >= a.domain.size || s.scope.last >= a.domain.size then throw .invalidTree
  changes a.domain s.rows (some ⟨max a.scope.first s.scope.first, min a.scope.last s.scope.last⟩)

/-- A logical owner has disjoint source variants. Only actual interval cuts
are stored; no edition enumeration or realized tree is needed to register it. -/
private def Article.variantSchedule (a : Article E G V) (variants : List (Sentence G V)) :
    Except Failure (Std.TreeMap Nat (Interval × Sentence G V)) := do
  let ordered := variants.mergeSort (fun l r =>
    (a.scope.intersect l.scope).first ≤ (a.scope.intersect r.scope).first)
  let mut last : Option Nat := none
  let mut schedule : Std.TreeMap Nat (Interval × Sentence G V) := {}
  for variant in ordered do
    let scope := a.scope.intersect variant.scope
    if scope.first > scope.last then throw .invalidTree
    if last.any (fun stop => scope.first ≤ stop) then throw .conflict
    schedule := schedule.insert scope.first (scope,variant)
    last := some scope.last
  return schedule

/-- Join the existing lazy change cuts of disjoint source variants. A gap
selects explicit absence; a following variant at the same boundary replaces
that absence. The actual tree is still forced at only the requested cut. -/
private def Article.variantChanges (a : Article E G V)
    (schedule : Std.TreeMap Nat (Interval × Sentence G V)) : Except Failure (Changes E G V) := do
  let mut cuts : Std.TreeMap Nat (Thunk (Except Failure (Prepared G V))) :=
    ({} : Std.TreeMap Nat (Thunk (Except Failure (Prepared G V)))).insert 0 (Thunk.mk fun _ => .error .absent)
  for (_,scope,variant) in schedule.toList do
    let plan ← a.plan variant
    for (bound,tree) in plan.cuts.toList do
      if scope.contains bound then cuts := cuts.insert bound tree
    if scope.last + 1 < a.domain.size then
      cuts := cuts.insert (scope.last+1) (Thunk.mk fun _ => .error .absent)
  return ⟨a.domain,cuts⟩

/-- The independent position witness is keyed by stable sentence and
edition. Neither the text nor the source digest comes from the tree. -/
private def Article.declaredVariant (a : Article E G V) (pin : E → Option Site)
    (key : ProvisionId) (s : Sentence G V) (e : E) : Except Failure Site := do
  let some i := a.domain.ordinal? e | throw Failure.missingEvidence
  if !(a.scope.contains i && s.scope.contains i) then throw Failure.absent
  let number ← choose s.numbers i
  let path ← choose s.addresses i
  let some site := pin e | throw Failure.missingEvidence
  if site.source.provision.law != .registered a.instrument then throw Failure.wrongSource
  if site.identity != key || site.position.article != number || site.address != path then throw Failure.wrongSource
  return site

/-- One actual logical source entry before attaching the independent corpus.
Only its own identity may be used to obtain a printed source. The existing
lazy change plan and declaration checks remain the runtime Entry fields. -/
structure EntryTemplate (E G V : Type) where
  identity : ProvisionId
  plan : Thunk (Except Failure (Changes E G V))
  declared : (E → Option Site) → E → Except Failure Site

def EntryTemplate.bindPin (entry : EntryTemplate E G V)
    (pin : ProvisionId → E → Option Site) : Entry E G V :=
  ⟨entry.identity,entry.plan,entry.declared (pin entry.identity)⟩

/-- Unrelated source owners cannot affect this entry. This is an
equality of the actual reader, not equality of its spelling or digest. -/
theorem EntryTemplate.bindPin_congr (entry : EntryTemplate E G V)
    (left right : ProvisionId → E → Option Site)
    (same : ∀ e, left entry.identity e = right entry.identity e) :
    entry.bindPin left = entry.bindPin right := by
  have agreed := funext same
  simp only [EntryTemplate.bindPin, agreed]

private def Article.entryVariants (a : Article E G V) :
    Except Failure (Std.TreeMap String (List (Sentence G V))) := do
  let valid := fun (w : Interval) => w.first ≤ w.last && w.last < a.domain.size
  if a.instrument.toList.all Char.isWhitespace || a.name.isAnonymous then throw .wrongSource
  if !valid a.scope || a.sentences.isEmpty then throw .invalidTree
  let mut variants : Std.TreeMap String (List (Sentence G V)) := {}
  for s in a.sentences do
    if s.owner.isAnonymous || !valid s.scope || s.numbers.isEmpty || s.addresses.isEmpty ||
        !s.numbers.all (valid ·.1) || !s.addresses.all (valid ·.1) then throw .invalidTree
    let key := a.key s.owner
    variants := variants.insert key.key (s :: variants.getD key.key [])
  return variants

private def Article.entryTemplate (a : Article E G V)
    (variants : Std.TreeMap String (List (Sentence G V))) (owner : Lean.Name) :
    Except Failure (EntryTemplate E G V) := do
  let key := a.key owner
  let members := variants.getD key.key []
  -- Do not conflate different Name structures with an equal serialized key.
  unless members.all (·.owner == owner) do throw .conflict
  match members with
  | [] => throw .invalidTree
  | [s] => return ⟨key,Thunk.mk fun _ => a.plan s,fun pin => a.declaredVariant pin key s⟩
  | _ =>
    let schedule ← a.variantSchedule members
    let declared := fun pin e => do
      let some i := a.domain.ordinal? e | throw Failure.missingEvidence
      let some (_,scope,s) := schedule.getEntryLE? i | throw Failure.absent
      unless scope.contains i do throw Failure.absent
      a.declaredVariant pin key s e
    return ⟨key,Thunk.mk fun _ => a.variantChanges schedule,declared⟩

/-- The same source construction, before selecting an independent pin.
This projection is useful in proofs that keep the owner map abstract. -/
def Article.entryTemplates (a : Article E G V) :
    Except Failure (List (EntryTemplate E G V)) := do
  let variants ← a.entryVariants
  a.owners.mapM (a.entryTemplate variants)

def Article.entries (a : Article E G V) (pin : ProvisionId → E → Option Site) :
    Except Failure (List (Entry E G V)) := do
  let variants ← a.entryVariants
  -- Attach the pin as each owner is constructed; no intermediate roster
  -- of templates or full version trees is materialized at runtime.
  a.owners.mapM fun owner => (a.entryTemplate variants owner).map (·.bindPin pin)

private theorem mapM_except_map {A B C : Type} (items : List A)
    (read : A → Except Failure B) (project : B → C) :
    items.mapM (fun item => (read item).map project) =
      (items.mapM read).map (List.map project) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    -- Rewrite the recursive fusion equality before unfolding Except.map;
    -- otherwise the projected lambda ceases to match the induction hypothesis.
    simp only [List.mapM_cons]
    rw [ih]
    cases found : read item <;> cases tail : rest.mapM read <;>
      simp [found,tail,Except.map,bind,Except.bind] <;> rfl

/-- Bind a source proof without rerunning the actual list of logical entries.
Both sides use the same variant checks, order, errors and deferred plans. -/
theorem Article.entries_bindPin (a : Article E G V) (pin : ProvisionId → E → Option Site) :
    a.entries pin = a.entryTemplates.map (List.map (·.bindPin pin)) := by
  unfold Article.entries Article.entryTemplates
  cases found : a.entryVariants with
  | error issue => simp [found, Except.map, bind, Except.bind]
  | ok variants =>
    simp only [found, bind, Except.bind]
    exact mapM_except_map a.owners (a.entryTemplate variants) (·.bindPin pin)

/-- Roster construction factors through the same entry-local proof projection.
The runtime still uses the fused per-owner construction in Article.entries. -/
theorem Article.roster_entries_bindPin (articles : List (Article E G V))
    (pin : ProvisionId → E → Option Site) :
    articles.mapM (·.entries pin) =
      (articles.mapM Article.entryTemplates).map (List.map (List.map (·.bindPin pin))) := by
  have same : (fun a : Article E G V => a.entries pin) =
      (fun a => a.entryTemplates.map (List.map (·.bindPin pin))) :=
    funext fun a => a.entries_bindPin pin
  rw [same]
  exact mapM_except_map articles Article.entryTemplates (List.map (·.bindPin pin))

end CnLaw.Syntax.Static

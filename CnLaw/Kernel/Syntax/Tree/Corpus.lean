import CnLaw.Kernel.Syntax.Tree.Static
import CnLaw.Kernel.Syntax.Source.Corpus

namespace CnLaw.Syntax.Static.Corpus
open CnLaw CnLaw.Syntax.Static

variable {E : Type}

def indexed [DecidableEq E] (archive : CorpusData E) (article : Article E Label Bindings) (e : E) :
    Option (List Site) := do
  let (ref,snapshot,digest) ← archive.metadata e
  let i ← article.domain.ordinal? e
  if !article.scope.contains i then return []
  let active := article.activeSentences i
  guard ((active.map (·.owner)).Nodup)
  let first ← active.head?
  let [(_,number)] := first.numbers.filter (fun w => w.1.contains i) | none
  let sourceGroups ← archive.rows number
  let printed := (sourceGroups.filter (fun w => w.1.contains e)).flatMap (·.2)
  -- Declaration order may group related historical clauses. Match the
  -- printed paragraph first; within a paragraph an explicit sentence
  -- ordinal takes precedence, otherwise retain local declaration order.
  let located ← active.mapM fun sentence => do
    let [(_,actualNumber)] := sentence.numbers.filter (fun w => w.1.contains i) | none
    guard (actualNumber == number)
    let [(_,address)] := sentence.addresses.filter (fun w => w.1.contains i) | none
    let label ← match address with
      | .paragraph label => some label
      | .sentence label _ nodes => if nodes.isEmpty then some label else none
      | .article => some "1"
    return (sentence,address,label)
  -- Shards must own complete printed paragraphs. Coverage of every paragraph
  -- is checked against the independent corpus at the whole registered roster.
  let labels := located.map (·.2.2)
  let sourceRows := printed.filter (fun row => labels.contains (toString row.paragraph))
  guard (!sourceRows.isEmpty && active.length == sourceRows.length)
  let bindings ← located.zipIdx.mapM fun ((sentence,address,label),j) => do
    let localOrdinal := ((located.take j).filter (fun row => row.2.2 == label)).length + 1
    let ordinal ← match address with
      | .paragraph _ => some localOrdinal
      | .sentence _ position _ => some position
      | .article => if printed.length == 1 then some 1 else none
    let [row] := sourceRows.filter (fun row => toString row.paragraph == label && row.sentence == ordinal) | none
    let para := row.paragraph
    let id := article.key sentence.owner
    let site : Site := ⟨id,⟨snapshot,digest,number,[para,ordinal]⟩,address,
      LawSource.SourceText.inEdition ref number address.key row.quotation⟩
    return (site,(label,ordinal))
  guard ((bindings.map (·.2)).eraseDups.length == sourceRows.length)
  return bindings.map (·.1)


/-- Selected actual sites in one edition. The document inventory comes from
the independent archive; an unrelated instrument never supplies coverage. -/
private def selectedCoordinates [DecidableEq E] (archive : CorpusData E)
    (articles : List (Article E Label Bindings)) (e : E) : Option (List (ArticleId × List Nat)) := do
  let (ref,_,_) ← archive.metadata e
  guard (articles.all (·.instrument == ref.instrument))
  let actual : List (List Site) ← articles.mapM (fun article => indexed archive article e)
  return actual.flatten.map (fun (site : Site) => (site.position.article,site.position.path))

private def coordinatesCover [DecidableEq E] (archive : CorpusData E) (e : E)
    (physical : List (ArticleId × List Nat)) (documents : List ArticleId) : Bool := Id.run do
  let expected : Option (List (List (ArticleId × List Nat))) := documents.mapM fun number => do
    let groups : List (List E × List CorpusRow) ← archive.rows number
    return ((groups.filter (fun w => w.1.contains e)).flatMap (·.2)).map
      (fun (row : CorpusRow) => (number, [row.paragraph,row.sentence]))
  let some rows := expected | return false
  let target := rows.flatten
  return physical.length == physical.eraseDups.length &&
    target.length == target.eraseDups.length &&
    physical.length == target.length && physical.all target.contains

private def covers [DecidableEq E] (archive : CorpusData E) (articles : List (Article E Label Bindings))
    (e : E) (documents : List ArticleId) : Bool :=
  (selectedCoordinates archive articles e).any (fun physical => coordinatesCover archive e physical documents)

/-- Audit a physically selected complete document from an arbitrary set of
registered shards of that document. Omitting a whole paragraph fails. -/
def coversDocument [DecidableEq E] (archive : CorpusData E) (articles : List (Article E Label Bindings))
    (e : E) (document : ArticleId) : Bool :=
  covers archive articles e [document]

/-- Each present physical document must be complete, even when the caller
intentionally registers only part of an instrument. For a complete instrument
request use `coversEdition`, which also rejects an omitted whole document. -/
def coversRegistered [DecidableEq E] (archive : CorpusData E) (articles : List (Article E Label Bindings))
    (e : E) : Bool :=
  (selectedCoordinates archive articles e).any fun physical =>
    coordinatesCover archive e physical ((physical.map (·.1)).eraseDups)

/-- Complete corpus audit at one edition. No historical tree expansion:
compare actual physical coordinates against the independent archive. -/
def coversEdition [DecidableEq E] (archive : CorpusData E) (articles : List (Article E Label Bindings))
    (e : E) : Bool := covers archive articles e archive.documents

private abbrev Input (E : Type) := Article E Label Bindings

private def lookupSite [DecidableEq E] (archive : CorpusData E) (article : (Input E)) (id : ProvisionId) (e : E) : Option Site := do
  let [site] := (← indexed archive article e).filter (·.identity == id) | none
  return site

def pin [DecidableEq E] (archive : CorpusData E) (articles : List (Input E)) (id : ProvisionId) (e : E) : Option Site := do
  let [article] := articles.filter fun a => a.sentences.any (fun s => a.key s.owner == id) | none
  lookupSite archive article id e

private def readCorpus [DecidableEq E] (archive : CorpusData E) (resolve : ProvisionId → E → Option Site)
    (id : ProvisionId) (ref : CnLaw.Edition.Reference) : Option Site := do
  let [e] := archive.editions.filter (fun e => (archive.metadata e).map (·.1) == some ref) | none
  resolve id e

def corpus [DecidableEq E] (archive : CorpusData E) (articles : List (Input E)) := readCorpus archive (pin archive articles)

-- Actual owner entries retain the declaring article. The list is local to an
-- article; only the shared checked map is carried between articles.
private abbrev OwnerRow (E : Type) := ProvisionId × (Input E)
private def ownerRows (article : (Input E)) : List (OwnerRow E) :=
  article.owners.map fun owner => (article.key owner, article)

/-- Proof-only flat owner roster, not called by ownerIndex. -/
def ownerEntries (articles : List (Input E)) : List (OwnerRow E) :=
  articles.flatMap ownerRows

/-- Actual source membership implies membership in the proof roster. -/
theorem memOwnerEntries (articles : List (Input E)) (article : (Input E)) (sentence : Sentence Label Bindings)
    (articleMem : article ∈ articles) (sentenceMem : sentence ∈ article.sentences) :
    (article.key sentence.owner,article) ∈ ownerEntries articles := by
  refine List.mem_flatMap.mpr ⟨article,articleMem,List.mem_map.mpr ⟨sentence.owner,?_,rfl⟩⟩
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨sentence,sentenceMem,rfl⟩)

def ownerIndex (articles : List (Input E)) :
    Except Failure (Std.TreeMap String (OwnerRow E)) :=
  checkedIndexGroups (·.1.key) ownerRows {} articles

private theorem ownerRow_nonempty (articles : List (Input E)) (row : (OwnerRow E))
    (member : row ∈ (ownerEntries articles)) : ¬ row.1.key.isEmpty := by
  obtain ⟨article, _, rowMem⟩ := List.mem_flatMap.mp member
  obtain ⟨owner, _, eqRow⟩ := List.mem_map.mp rowMem
  rw [← eqRow]
  exact article.key_nonempty owner

theorem ownerIndex_complete (articles : List (Input E))
    (unique : ((ownerEntries articles).map (·.1.key)).Nodup) :
    ∃ owners, ownerIndex articles = .ok owners ∧
      ∀ row ∈ (ownerEntries articles), owners[row.1.key]? = some row := by
  obtain ⟨owners, built⟩ := checkedIndex_complete (·.1.key) (ownerEntries articles)
    {} unique (ownerRow_nonempty articles) (fun _ _ => Std.TreeMap.getElem?_emptyc)
  refine ⟨owners, ?_, ?_⟩
  · simpa [ownerIndex, checkedIndexGroups_flatMap, ownerEntries] using built
  · intro row member
    exact checkedIndex_lookupNew (·.1.key) _ built member

/-- The actual indexed corpus reads the declared article, not a same-spelling
term or an arbitrary source from another historical edition. -/
def ownerPin [DecidableEq E] (archive : CorpusData E) (owners : Std.TreeMap String (OwnerRow E)) (id : ProvisionId) (e : E) :
    Option Site := do
  let (_, article) ← owners[id.key]?
  lookupSite archive article id e

theorem ownerPin_exact [DecidableEq E] (archive : CorpusData E) {owners : Std.TreeMap String (OwnerRow E)}
    {id : ProvisionId} {article : (Input E)} {e : E}
    (found : owners[id.key]? = some (id,article)) :
    ownerPin archive owners id e = lookupSite archive article id e := by
  simp [ownerPin, found]

/-- With exactly one author owner for an identity, the independent original
corpus lookup uses that same article. This includes every historical edition. -/
private theorem pin_unique_owner [DecidableEq E] (archive : CorpusData E) (articles : List (Input E)) (id : ProvisionId)
    (article : (Input E)) (e : E)
    (unique : articles.filter (fun a => a.sentences.any (fun s => a.key s.owner == id)) = [article]) :
    pin archive articles id e = lookupSite archive article id e := by
  simp [pin, unique]

/-- Produce the unique owner witness from source-only membership and cardinality,
without deciding equality of complete authored article values. -/
theorem uniqueOwnerOfCardinality (articles : List (Input E)) (id : ProvisionId)
    (article : (Input E)) (member : article ∈ articles)
    (owned : article.sentences.any (fun s => article.key s.owner == id) = true)
    (one : (articles.filter (fun a => a.sentences.any (fun s => a.key s.owner == id))).length = 1) :
    articles.filter (fun a => a.sentences.any (fun s => a.key s.owner == id)) = [article] := by
  have hit : article ∈ articles.filter (fun a => a.sentences.any (fun s => a.key s.owner == id)) :=
    List.mem_filter.mpr ⟨member, owned⟩
  obtain ⟨only, eqList⟩ := List.length_eq_one_iff.mp one
  rw [eqList] at hit
  have same := List.mem_singleton.mp hit
  simpa [same] using eqList

/-- Index logical sentence keys once. An edition request materializes only
the matching article's address table. No trees or per-edition programs are
constructed by this lookup. -/
def registryFor [DecidableEq E] (archive : CorpusData E) (reference : E → Option Edition.Reference) (articles : List (Input E)) : Except Failure (Registry E) := do
  let owners ← ownerIndex articles
  let resolve := ownerPin archive owners
  registry reference (readCorpus archive resolve) resolve articles

/-- Source-point proofs reuse the actual indexed published-corpus owner's
reverse address lookup, without normalizing the full registry. -/
theorem registryFor_sourceOwners_exact [DecidableEq E] (archive : CorpusData E)
    (reference : E → Option Edition.Reference) (articles : List (Input E))
    (db : Registry E) (built : registryFor archive reference articles = .ok db) :
    db.sourceOwners = addressOwnerLookup articles := by
  cases indexed : ownerIndex articles with
  | error issue => simp [registryFor,indexed,bind,Except.bind] at built
  | ok owners =>
    have actual : registry reference (readCorpus archive (ownerPin archive owners))
        (ownerPin archive owners) articles = .ok db := by
      simpa [registryFor,indexed,bind,Except.bind] using built
    exact registry_sourceOwners_exact reference (readCorpus archive (ownerPin archive owners))
      (ownerPin archive owners) articles (fun _ _ _ => []) db actual

/-- The exact successful indexed registry shares its declared model resolver
with the actual registered source base. No model is inferred from mere
source ownership or from another registry. -/
theorem registryFor_sourceModel_usesDeclarations [DecidableEq E] (archive : CorpusData E)
    (reference : E → Option Edition.Reference) (first : Input E) (rest : List (Input E))
    (owners : Std.TreeMap String (OwnerRow E))
    (indexed : ownerIndex (first :: rest) = .ok owners)
    (db : Registry E) (built : registryFor archive reference (first :: rest) = .ok db) :
    ∃ base, db.model = modelFromDeclarations base first rest ∧
      base.reference = db.reference ∧ base.record = db.record ∧
      base.corpus = db.corpus ∧ base.targets = db.targets := by
  have actual : registry reference (readCorpus archive (ownerPin archive owners))
      (ownerPin archive owners) (first :: rest) = .ok db := by
    simpa [registryFor,indexed,bind,Except.bind] using built
  exact registry_sourceModel_usesDeclarations reference (readCorpus archive (ownerPin archive owners))
    (ownerPin archive owners) first rest (fun _ _ _ => []) db actual

/-- The exact successful indexed registry shares its declared model resolver
with the actual registered source base. No model is inferred from mere
source ownership or from another registry. -/
theorem registryFor_model_usesDeclarations [DecidableEq E] (archive : CorpusData E)
    (reference : E → Option Edition.Reference) (first : Input E) (rest : List (Input E))
    (owners : Std.TreeMap String (OwnerRow E))
    (indexed : ownerIndex (first :: rest) = .ok owners)
    (db : Registry E) (built : registryFor archive reference (first :: rest) = .ok db) :
    ∃ base, db.model = modelFromDeclarations base first rest := by
  obtain ⟨base,model,_,_,_,_⟩ :=
    registryFor_sourceModel_usesDeclarations archive reference first rest owners indexed db built
  exact ⟨base,model⟩

/-- The exact checked exported-name lookup of the successful owner-index
registry, before any selected target occurrence is materialized. -/
theorem registryFor_targets_usesDeclarations [DecidableEq E] (archive : CorpusData E)
    (reference : E → Option Edition.Reference) (first : Input E) (rest : List (Input E))
    (owners : Std.TreeMap String (OwnerRow E))
    (indexed : ownerIndex (first :: rest) = .ok owners)
    (db : Registry E) (built : registryFor archive reference (first :: rest) = .ok db) :
    ∀ caller edition name, .ok (db.targets caller edition name) =
      targetsFromDeclarations first rest (fun _ _ _ => []) caller edition name := by
  have actual : registry reference (readCorpus archive (ownerPin archive owners))
      (ownerPin archive owners) (first :: rest) = .ok db := by
    simpa [registryFor,indexed,bind,Except.bind] using built
  exact registry_targets_usesDeclarations reference (readCorpus archive (ownerPin archive owners))
    (ownerPin archive owners) first rest (fun _ _ _ => []) db actual

/-- Compose the exact owner-index decision with the existing registration
certificate. A proof may keep the owner map and registered records abstract;
it cannot substitute a different pin or bypass any source/declaration check. -/
theorem registryFor_record_complete [DecidableEq E] (archive : CorpusData E)
    (reference : E → Option Edition.Reference) (first : Input E)
    (rest : List (Input E)) (owners : Std.TreeMap String (OwnerRow E))
    (indexed : ownerIndex (first :: rest) = .ok owners)
    (entries : List (List (Entry E Label Bindings)))
    (instrument : (first :: rest).all (·.instrument == first.instrument) = true)
    (geometry : declarationGeometryValid (first :: rest) = true)
    (sourceEntries : (first :: rest).mapM (·.entries (ownerPin archive owners)) = .ok entries)
    (unique : (entries.flatten.map (·.identity.key)).Nodup)
    (nonempty : ∀ entry ∈ entries.flatten, ¬ entry.identity.key.isEmpty) :
    ∃ db, registryFor archive reference (first :: rest) = .ok db ∧
      db.reference = reference ∧ db.corpus = readCorpus archive (ownerPin archive owners) ∧
      (∀ entry ∈ entries.flatten, ∀ edition,
        db.record entry.identity edition = entry.read edition) := by
  obtain ⟨db,built,ref,pinned,records⟩ := registry_record_complete reference
    (readCorpus archive (ownerPin archive owners)) (ownerPin archive owners) first rest
    (fun _ _ _ => []) entries instrument geometry sourceEntries unique nonempty
  exact ⟨db, by simp [registryFor, indexed, bind, Except.bind, built], ref,pinned,records⟩

/-- Compose the proved owner roster with closed source templates. The
source-bound entry readers are attached to the actual owner map, and each
returned record is the corresponding local Entry.read. -/
theorem registryFor_templates_complete [DecidableEq E] (archive : CorpusData E)
    (reference : E → Option Edition.Reference) (first : Input E) (rest : List (Input E))
    (templates : List (List (EntryTemplate E Label Bindings)))
    (uniqueOwners : ((ownerEntries (first :: rest)).map (·.1.key)).Nodup)
    (instrument : (first :: rest).all (·.instrument == first.instrument) = true)
    (geometry : declarationGeometryValid (first :: rest) = true)
    (sourceTemplates : (first :: rest).mapM Article.entryTemplates = .ok templates)
    (unique : (templates.flatten.map (·.identity.key)).Nodup)
    (nonempty : ∀ entry ∈ templates.flatten, ¬ entry.identity.key.isEmpty) :
    ∃ owners db, ownerIndex (first :: rest) = .ok owners ∧
      (∀ row ∈ ownerEntries (first :: rest), owners[row.1.key]? = some row) ∧
      registryFor archive reference (first :: rest) = .ok db ∧
      db.reference = reference ∧ db.corpus = readCorpus archive (ownerPin archive owners) ∧
      (∀ template ∈ templates.flatten, ∀ edition,
        db.record template.identity edition = (template.bindPin (ownerPin archive owners)).read edition) := by
  obtain ⟨owners,indexed,found⟩ := ownerIndex_complete (first :: rest) uniqueOwners
  let attach := fun (entry : EntryTemplate E Label Bindings) => entry.bindPin (ownerPin archive owners)
  let entries := templates.map (List.map attach)
  have sourceEntries : (first :: rest).mapM (·.entries (ownerPin archive owners)) = .ok entries := by
    rw [Article.roster_entries_bindPin, sourceTemplates]
    rfl
  have flat : entries.flatten = templates.flatten.map attach := by
    unfold entries
    induction templates with
    | nil => rfl
    | cons group rest ih => simp [List.flatten_cons, List.map_append, ih]
  have keys : entries.flatten.map (·.identity.key) = templates.flatten.map (·.identity.key) := by
    rw [flat, List.map_map]
    rfl
  have present : ∀ entry ∈ entries.flatten, ¬ entry.identity.key.isEmpty := by
    intro entry member
    rw [flat] at member
    obtain ⟨template,mem,same⟩ := List.mem_map.mp member
    subst entry
    exact nonempty template mem
  obtain ⟨db,built,ref,pinned,records⟩ := registryFor_record_complete archive reference first rest
    owners indexed entries instrument geometry sourceEntries (keys.symm ▸ unique) present
  refine ⟨owners,db,indexed,found,built,ref,pinned,?_⟩
  intro template member edition
  have bound : attach template ∈ entries.flatten := by
    rw [flat]
    exact List.mem_map.mpr ⟨template,member,rfl⟩
  exact records (attach template) bound edition

/-- Pointwise equality of the independent pin for one actual legal identity
is enough to identify the existing corpus reader for that same identity.
No other owner, edition, source or model callback is substituted. -/
theorem ownerCorpus_key_exact [DecidableEq E] (archive : CorpusData E)
    (articles : List (Input E)) (owners : Std.TreeMap String (OwnerRow E))
    (key : ProvisionId)
    (same : ∀ e, ownerPin archive owners key e = pin archive articles key e) :
    readCorpus archive (ownerPin archive owners) key = corpus archive articles key := by
  funext ref
  unfold corpus readCorpus
  cases h : archive.editions.filter (fun e => (archive.metadata e).map (·.1) == some ref) with
  | nil => rfl
  | cons e rest =>
    cases rest with
    | nil => exact same e
    | cons next rest => rfl

/-- The precise owner-index read used by registryFor agrees with the independently
pinned corpus entry whenever the actual legal identity has its unique owner.
This statement does not claim that the subsequent term registry has succeeded. -/
theorem registryOwnerPin [DecidableEq E] (archive : CorpusData E) (articles : List (Input E))
    (uniqueKeys : ((ownerEntries articles).map (·.1.key)).Nodup)
    (id : ProvisionId) (article : (Input E))
    (member : (id,article) ∈ (ownerEntries articles))
    (uniqueOwner : articles.filter (fun a => a.sentences.any (fun s => a.key s.owner == id)) = [article]) :
    ∃ owners, ownerIndex articles = .ok owners ∧
      ∀ e, ownerPin archive owners id e = pin archive articles id e := by
  obtain ⟨owners, built, found⟩ := ownerIndex_complete articles uniqueKeys
  refine ⟨owners, built, ?_⟩
  intro e
  exact (ownerPin_exact archive (found (id,article) member)).trans
    (pin_unique_owner archive articles id article e uniqueOwner).symm

/-- A chosen real source template has the same registered record and corpus
reader under the independent pin. The exact owner occurrence and unique
source identity are premises; references to other identities remain checked
separately. This is shared by every law/edition, including multiple source
keys of one proof. -/
theorem registryFor_stableTemplates_complete [DecidableEq E] (archive : CorpusData E)
    (reference : E → Option Edition.Reference) (first : Input E) (rest : List (Input E))
    (templates : List (List (EntryTemplate E Label Bindings)))
    (uniqueOwners : ((ownerEntries (first :: rest)).map (·.1.key)).Nodup)
    (instrument : (first :: rest).all (·.instrument == first.instrument) = true)
    (geometry : declarationGeometryValid (first :: rest) = true)
    (sourceTemplates : (first :: rest).mapM Article.entryTemplates = .ok templates)
    (unique : (templates.flatten.map (·.identity.key)).Nodup)
    (nonempty : ∀ entry ∈ templates.flatten, ¬ entry.identity.key.isEmpty)
    :
    ∃ db, registryFor archive reference (first :: rest) = .ok db ∧
      db.reference = reference ∧
      ∀ (key : ProvisionId) (article : Input E) (template : EntryTemplate E Label Bindings),
        templates.flatten.find? (fun item => item.identity == key) = some template →
        (key,article) ∈ ownerEntries (first :: rest) →
        (first :: rest).filter (fun a => a.sentences.any (fun s => a.key s.owner == key)) = [article] →
        db.corpus key = corpus archive (first :: rest) key ∧ template.identity = key ∧
          (∀ e, db.record key e = (template.bindPin (pin archive (first :: rest))).read e) := by
  obtain ⟨owners,db,indexed,_,built,ref,pinned,records⟩ := registryFor_templates_complete
    archive reference first rest templates uniqueOwners instrument geometry sourceTemplates unique nonempty
  refine ⟨db,built,ref,?_⟩
  intro key article template found member uniqueOwner
  have templateMember := List.mem_of_find?_eq_some found
  have foundMatches := List.find?_some
    (p := fun item : EntryTemplate E Label Bindings => item.identity == key) found
  have sameKey : template.identity = key := beq_iff_eq.mp foundMatches
  obtain ⟨sameOwners,ownerBuilt,localPin⟩ := registryOwnerPin archive (first :: rest)
    uniqueOwners key article member uniqueOwner
  have ownerEq : owners = sameOwners := Except.ok.inj (indexed.symm.trans ownerBuilt)
  have pointPin : ∀ e, ownerPin archive owners key e = pin archive (first :: rest) key e := by
    rw [ownerEq]
    exact localPin
  have pointCorpus : db.corpus key = corpus archive (first :: rest) key := by
    rw [pinned]
    exact ownerCorpus_key_exact archive (first :: rest) owners key pointPin
  refine ⟨pointCorpus,sameKey,?_⟩
  intro e
  have pinEq : ∀ j, ownerPin archive owners template.identity j =
      pin archive (first :: rest) template.identity j := by
    rw [sameKey]
    exact pointPin
  rw [← sameKey, records template templateMember e, template.bindPin_congr _ _ pinEq]

/-- One-point projection of the same checked registry certificate. -/
theorem registryFor_stableTemplate_complete [DecidableEq E] (archive : CorpusData E)
    (reference : E → Option Edition.Reference) (first : Input E) (rest : List (Input E))
    (templates : List (List (EntryTemplate E Label Bindings)))
    (uniqueOwners : ((ownerEntries (first :: rest)).map (·.1.key)).Nodup)
    (instrument : (first :: rest).all (·.instrument == first.instrument) = true)
    (geometry : declarationGeometryValid (first :: rest) = true)
    (sourceTemplates : (first :: rest).mapM Article.entryTemplates = .ok templates)
    (unique : (templates.flatten.map (·.identity.key)).Nodup)
    (nonempty : ∀ entry ∈ templates.flatten, ¬ entry.identity.key.isEmpty)
    (key : ProvisionId) (article : Input E) (template : EntryTemplate E Label Bindings)
    (found : templates.flatten.find? (fun item => item.identity == key) = some template)
    (member : (key,article) ∈ ownerEntries (first :: rest))
    (uniqueOwner : (first :: rest).filter (fun a => a.sentences.any (fun s => a.key s.owner == key)) = [article]) :
    ∃ db, registryFor archive reference (first :: rest) = .ok db ∧
      db.reference = reference ∧ db.corpus key = corpus archive (first :: rest) key ∧
      template.identity = key ∧
      (∀ e, db.record key e = (template.bindPin (pin archive (first :: rest))).read e) := by
  obtain ⟨db,built,ref,points⟩ := registryFor_stableTemplates_complete archive reference first rest
    templates uniqueOwners instrument geometry sourceTemplates unique nonempty
  obtain ⟨pointCorpus,sameKey,records⟩ := points key article template found member uniqueOwner
  exact ⟨db,built,ref,pointCorpus,sameKey,records⟩

end CnLaw.Syntax.Static.Corpus

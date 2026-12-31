-- @audit-tag citizenship-record-certificate
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»

open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution.Tests.Sources
open GeneralPrinciple PrivateProperty CitizenshipAndRights

namespace CitizenshipRecordCertificate
private def first := Preamble.Paragraph05.preamble
private def rest := [article1,article13,article33]
private def sources := first :: rest
private def sourceTemplates := sources.mapM Article.entryTemplates

def citizenKey := article33.key `defineCitizenship
def citizenOriginOld := article13.key `protectListedOwnership
def citizenOrigin := article13.key `privatePropertyRight

private def stableTemplate (key : ProvisionId) : Option (EntryTemplate Edition Label Bindings) := do
  let rows ← sourceTemplates.toOption
  rows.flatten.find? (fun item => item.identity == key)

def localRecord (key : ProvisionId) (edition : Edition) : Except Failure (Record Label Bindings) := do
  let some template := stableTemplate key | throw .absent
  (template.bindPin (HistoricalCorpus.pin sources)).read edition

private theorem ownerRoster : ((Corpus.ownerEntries sources).map (·.1.key)).Nodup := by
  decide +kernel
private theorem instruments : sources.all (·.instrument == first.instrument) = true := by
  decide +kernel
private theorem geometry : declarationGeometryValid sources = true := by
  decide +kernel
private theorem templateRoster : (sourceTemplates.toOption.map fun rows =>
    decide ((rows.flatten.map (·.identity.key)).Nodup) &&
      rows.flatten.all (fun r => !r.identity.key.isEmpty)) = some true := by
  decide +kernel

/-- One actual checked registry, independently certified at every requested
source point. The roster and registration witnesses are shared. -/
private theorem actualPoints :
    ∃ db, HistoricalCorpus.registryFor sources = .ok db ∧
      db.reference = articlePreparedWindows.referenceFor? ∧
      ∀ (key : ProvisionId) (article : Article Edition Label Bindings),
        article ∈ sources →
        (article.sentences.any (fun s => article.key s.owner == key) = true) →
        (sources.filter (fun a => a.sentences.any (fun s => a.key s.owner == key))).length = 1 →
        (stableTemplate key).isSome = true →
        db.corpus key = HistoricalCorpus.corpus sources key ∧
        (∀ edition, db.record key edition = localRecord key edition) := by
  have roster := templateRoster
  cases h : sourceTemplates with
  | error issue => simp [h,Except.toOption] at roster
  | ok templates =>
    have valid : decide ((templates.flatten.map (·.identity.key)).Nodup) &&
        templates.flatten.all (fun r => !r.identity.key.isEmpty) = true := by
      simpa [h,Except.toOption] using roster
    have parts := Bool.and_eq_true_iff.mp valid
    have unique : (templates.flatten.map (·.identity.key)).Nodup := of_decide_eq_true parts.1
    have nonempty : ∀ entry ∈ templates.flatten, ¬ entry.identity.key.isEmpty := by
      intro entry member
      have good := List.all_eq_true.mp parts.2 entry member
      simpa using good
    obtain ⟨db,built,ref,points⟩ := Corpus.registryFor_stableTemplates_complete
      HistoricalCorpus.archive articlePreparedWindows.referenceFor? first rest templates
      ownerRoster instruments geometry h unique nonempty
    refine ⟨db,built,ref,?_⟩
    intro key article articleMem owned one present
    have uniqueOwner := Corpus.uniqueOwnerOfCardinality sources key article articleMem owned one
    obtain ⟨sentence,sentenceMem,sentenceKey⟩ := List.any_eq_true.mp owned
    have sameKey : article.key sentence.owner = key := beq_iff_eq.mp sentenceKey
    have ownerMember : (key,article) ∈ Corpus.ownerEntries sources := by
      rw [← sameKey]
      exact Corpus.memOwnerEntries sources article sentence articleMem sentenceMem
    have choice : stableTemplate key = templates.flatten.find? (fun item => item.identity == key) := by
      unfold stableTemplate
      rw [h] <;> rfl
    cases found : templates.flatten.find? (fun item => item.identity == key) with
    | none =>
      rw [choice,found] at present <;> cases present
    | some template =>
      have chosen : stableTemplate key = some template := choice.trans found
      obtain ⟨corpus,_,records⟩ := points key article template found ownerMember uniqueOwner
      refine ⟨corpus,?_⟩
      intro edition
      rw [records]
      unfold localRecord
      rw [chosen] <;> rfl

/-- Exact defining and cited records are in the same actual registry.
Being the cited legal identity is not inferred from equal spelling. -/
theorem actualCitizenRecords :
    ∃ db, HistoricalCorpus.registryFor sources = .ok db ∧
      db.reference = articlePreparedWindows.referenceFor? ∧
      db.corpus citizenKey = HistoricalCorpus.corpus sources citizenKey ∧
      db.corpus citizenOrigin = HistoricalCorpus.corpus sources citizenOrigin ∧
      db.corpus citizenOriginOld = HistoricalCorpus.corpus sources citizenOriginOld ∧
      ∀ edition, db.record citizenKey edition = localRecord citizenKey edition ∧
        db.record citizenOrigin edition = localRecord citizenOrigin edition ∧
        db.record citizenOriginOld edition = localRecord citizenOriginOld edition := by
  obtain ⟨db,built,ref,points⟩ := actualPoints
  have member33 : article33 ∈ sources := List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have member13 : article13 ∈ sources := List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨corpus,records⟩ := points citizenKey article33 member33
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨sourceCorpus,sourceRecords⟩ := points citizenOrigin article13 member13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨oldCorpus,oldRecords⟩ := points citizenOriginOld article13 member13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨db,built,ref,corpus,sourceCorpus,oldCorpus,
    fun edition => ⟨records edition,sourceRecords edition,oldRecords edition⟩⟩

private theorem checkedGet {A F : Type} (result : Except F A)
    (ready : result.toOption.isSome = true) :
    result = .ok (result.toOption.get ready) := by
  cases result <;> simp [Except.toOption] at ready ⊢

-- Certify each local raw source read once, before introducing any dependent
-- registry/selected value. Its exact successful read is then reused.
private theorem definitionReady : (localRecord citizenKey .amended2018).toOption.isSome = true := by
  decide +kernel
private theorem originReady : (localRecord citizenOrigin .amended2018).toOption.isSome = true := by
  decide +kernel

private def definitionRecord : Record Label Bindings :=
  (localRecord citizenKey .amended2018).toOption.get definitionReady
private def originRecord : Record Label Bindings :=
  (localRecord citizenOrigin .amended2018).toOption.get originReady

private theorem definitionRecordExact : localRecord citizenKey .amended2018 = .ok definitionRecord :=
  checkedGet _ definitionReady
private theorem originRecordExact : localRecord citizenOrigin .amended2018 = .ok originRecord :=
  checkedGet _ originReady

private def currentRef := (articlePreparedWindows.referenceFor? .amended2018).get (by decide +kernel)
private theorem currentRefExact : articlePreparedWindows.referenceFor? .amended2018 = some currentRef := by rfl

-- Independent actual pin, identity and text checks (the three conjuncts of
-- the existing verify reader). These closed proofs involve no registry
-- value; the proof below only transports them along its checked corpus Eq.
private theorem definitionSite : definitionRecord.site.matches citizenKey currentRef = true := by
  decide +kernel
private theorem definitionCorpus :
    (HistoricalCorpus.corpus sources citizenKey currentRef == some definitionRecord.site) = true := by
  decide +kernel
private theorem definitionText :
    (definitionRecord.tree.index.text == definitionRecord.site.source.quotation) = true := by
  decide +kernel
private theorem originSite : originRecord.site.matches citizenOrigin currentRef = true := by
  decide +kernel
private theorem originCorpusLocal :
    (HistoricalCorpus.corpus sources citizenOrigin currentRef == some originRecord.site) = true := by
  decide +kernel
private theorem originText :
    (originRecord.tree.index.text == originRecord.site.source.quotation) = true := by
  decide +kernel
private def written := `protectListedOwnership.citizenTerm

-- The old Article 13 neutral atom remains the exact referenced payload.
-- The two aliases are certified by the same generic actual projection.
def citizenIdentity : ObjectId := ⟨"cn.constitution.citizen"⟩

private def definitionWritten := `defineCitizenship.citizenClass
private def originWritten := `privatePropertyRight.citizenScope
private def definitionData := (projectedAliasWitness sources citizenKey .amended2018
  definitionWritten).get (by decide +kernel)
private def originData := (projectedAliasWitness sources citizenOrigin .amended2018
  originWritten).get (by decide +kernel)

private theorem actualOwners :
    definitionData.owner = citizenKey ∧ originData.owner = citizenOrigin ∧
      definitionData.targetOwner = citizenOriginOld ∧ originData.targetOwner = citizenOriginOld := by
  decide +kernel

private theorem sharedPayload : originData.value = definitionData.value := by decide +kernel

-- Under the old owner's own namespace, this is precisely the named source
-- declaration (full payload), irrespective of the alias lookup key spelling.
private theorem actualOldAtom :
    ((projectedModelName sources citizenOriginOld `protectListedOwnership.citizen).toOption.bind
      (fun n => (projectedModelDefinitions sources citizenOriginOld .amended2018 n).toOption)) =
      some [(citizenOriginOld,.atom definitionData.value)] := by decide +kernel

private theorem exactOk {F A : Type} (result : Except F A) (value : A)
    (h : result.toOption = some value) : result = .ok value := by
  cases result with
  | error issue => simp [Except.toOption] at h
  | ok actual => exact congrArg Except.ok (Option.some.inj h)

private theorem citizenBearing :
    (definitionData.value.identity.isSome || definitionData.value.referent.isSome) = true := by
  decide +kernel
private theorem citizenReference : payloadReference definitionData.value = .ok (.object citizenIdentity) :=
  exactOk _ _ (by decide +kernel)

private theorem actualTarget :
    targetsFromDeclarations first rest (fun _ _ _ => []) citizenKey .amended2018 written =
      .ok [(citizenOrigin,written)] := by
  rw [← projectedTargets_exact first rest (fun _ _ _ => []) citizenKey .amended2018 written geometry]
  exact exactOk _ _ (by decide +kernel)

-- Raw source point proofs are closed before the actual registry enters the
-- proof. The checked ordinary Hit and term readers authenticate attachment.
private theorem optionExact {A : Type} (value : Option A) (ready : value.isSome = true) :
    value = some (value.get ready) := by
  cases value with
  | none => simp at ready
  | some value => rfl

private structure RawNamedPoint (record : Record Label Bindings) (name : Lean.Name) where
  id : Nat
  node : Occurrence Label Bindings
  bound : record.tree.index.named[name]? = some id
  located : record.tree.index.nodes[id]? = some node

private def rawNamedPoint (record : Record Label Bindings) (name : Lean.Name)
    (present : (record.tree.index.named[name]?).isSome = true)
    (located : (record.tree.index.nodes[(record.tree.index.named[name]?).get present]?).isSome = true) :
    RawNamedPoint record name :=
  ⟨_,_,optionExact _ present,optionExact _ located⟩

private def RawNamedPoint.attach {db : Registry Edition} {key : ProvisionId}
    {record : Record Label Bindings} {name : Lean.Name} (p : RawNamedPoint record name)
    (s : Selected db key) (recorded : s.record = record) : Hit s name :=
  ⟨p.id,p.node,by rw [recorded]; exact p.bound,by rw [recorded]; exact p.located⟩

private theorem RawNamedPoint.certified {db : Registry Edition} {key : ProvisionId}
    {record : Record Label Bindings} {name : Lean.Name} (p : RawNamedPoint record name)
    (s : Selected db key) (recorded : s.record = record) :
    ∃ hit, query s name = .ok hit ∧ hit = p.attach s recorded :=
  ⟨p.attach s recorded,(p.attach s recorded).query_exact,rfl⟩

private theorem contiguousCertified {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) (name : Lean.Name) (c : Cursor s)
    (unique : s.record.tree.index.terms[name]? = some [c.id])
    (declared : name ∈ c.node.row.exports)
    (noSegments : c.node.row.grammar.segments.filter (·.1 == name) = []) :
    ∃ term, s.term name = .ok term ∧
      term = TermOccurrence.checkedContiguous s name c unique declared noSegments :=
  ⟨TermOccurrence.checkedContiguous s name c unique declared noSegments,
    s.term_checkedContiguous name c unique declared noSegments,rfl⟩

private def rootPoint := rawNamedPoint definitionRecord `defineCitizenship
  (by decide +kernel) (by decide +kernel)
private def kindPoint := rawNamedPoint definitionRecord `defineCitizenship.definitionKind
  (by decide +kernel) (by decide +kernel)
private def citizenPoint := rawNamedPoint definitionRecord `defineCitizenship.citizenClass
  (by decide +kernel) (by decide +kernel)

private def originId : Nat :=
  ((originRecord.tree.index.terms[written]?).get (by decide +kernel)).head!
private theorem originUnique : originRecord.tree.index.terms[written]? = some [originId] := by
  decide +kernel
private theorem originNodeReady : (originRecord.tree.index.nodes[originId]?).isSome = true := by
  decide +kernel
private def originNode := (originRecord.tree.index.nodes[originId]?).get originNodeReady
private theorem originNodeExact : originRecord.tree.index.nodes[originId]? = some originNode :=
  optionExact _ originNodeReady
private theorem originDeclared : written ∈ originNode.row.exports := by decide +kernel
private theorem originNoSegments : originNode.row.grammar.segments.filter (·.1 == written) = [] := by
  decide +kernel

-- Exact local syntax facts needed by the ordinary semantic and citation
-- readers. The type is parametrized by real selected cursors, not a law
-- decision; no identity is derived from a matching word.
private structure DefinitionLocalShape {db : Registry Edition} {s : Selected db citizenKey}
    (kind citizen : Cursor s) : Prop where
  modality : kind.modality = some .definition
  head : citizen.head = some citizen
  aliases : (citizen.node.row.grammar.references.filterMap fun link =>
    match link with | .alias n _ _ => some n | _ => none) = [definitionWritten]
  noDirect : citizen.node.row.value.getD [] = []
  named : citizen.node.row.names.contains definitionWritten = true
  cited : Link.exported written ∈ citizen.node.row.grammar.references
  terms : (citizen.node.row.grammar.references.filterMap fun link =>
    match link with | .exported n => some n | _ => none) = [written]
  aliasFlag : citizen.node.row.grammar.references.any (fun link =>
    match link with | .alias .. => true | _ => false) = true

-- Proof-only facts extracted from an actual node once, with actual field
-- equalities carried by the witness. Existing semantic readers still
-- certify the attached selected cursor; these witnesses confer no authority.
private structure DirectModalityWitness (node : Occurrence Label Bindings) (kind : NKind) where
  value : SourcePayloadBinding
  direct : node.row.value = some [value]
  aliases : (node.row.grammar.references.filterMap fun link =>
    match link with | .alias n _ _ => some n | _ => none) = []
  meaning : value.meaning = some (.modality kind)

private def checkedDirectModality (node : Occurrence Label Bindings) (kind : NKind) :
    Option (DirectModalityWitness node kind) :=
  match direct : node.row.value with
  | some [value] =>
    if aliases : (node.row.grammar.references.filterMap fun link =>
        match link with | .alias n _ _ => some n | _ => none) = [] then
      if meaning : value.meaning = some (.modality kind) then
        some ⟨value,direct,aliases,meaning⟩
      else none
    else none
  | _ => none

private structure AliasNodeWitness (node : Occurrence Label Bindings) (name : Lean.Name) : Type where
  aliases : (node.row.grammar.references.filterMap fun link =>
    match link with | .alias n _ _ => some n | _ => none) = [name]
  noDirect : node.row.value.getD [] = []
  named : node.row.names.contains name = true
  aliasFlag : node.row.grammar.references.any (fun link =>
    match link with | .alias .. => true | _ => false) = true

private def checkedAliasNode (node : Occurrence Label Bindings) (name : Lean.Name) :
    Option (AliasNodeWitness node name) :=
  if aliases : (node.row.grammar.references.filterMap fun link =>
      match link with | .alias n _ _ => some n | _ => none) = [name] then
    if noDirect : node.row.value.getD [] = [] then
      if named : node.row.names.contains name = true then
        if aliasFlag : node.row.grammar.references.any (fun link =>
          match link with | .alias .. => true | _ => false) = true then
          some ⟨aliases,noDirect,named,aliasFlag⟩
        else none
      else none
    else none
  else none

private structure CitedAliasNodeWitness (node : Occurrence Label Bindings) (name term : Lean.Name) : Type where
  base : AliasNodeWitness node name
  cited : Link.exported term ∈ node.row.grammar.references
  terms : (node.row.grammar.references.filterMap fun link =>
    match link with | .exported n => some n | _ => none) = [term]

private def checkedCitedAliasNode (node : Occurrence Label Bindings) (name term : Lean.Name) :
    Option (CitedAliasNodeWitness node name term) := do
  let base ← checkedAliasNode node name
  if cited : Link.exported term ∈ node.row.grammar.references then
    if terms : (node.row.grammar.references.filterMap fun link =>
      match link with | .exported n => some n | _ => none) = [term] then
      some ⟨base,cited,terms⟩
    else none
  else none

private def kindRead := checkedDirectModality kindPoint.node .definition
private theorem kindReadReady : kindRead.isSome = true := by decide +kernel
private def kindEvidence := kindRead.get kindReadReady
private def citizenRead := checkedCitedAliasNode citizenPoint.node definitionWritten written
private theorem citizenReadReady : citizenRead.isSome = true := by decide +kernel
private def citizenEvidence := citizenRead.get citizenReadReady

-- Construct the selected shape under entirely symbolic record, point and
-- field witnesses. A real closed record never enters dependent elaboration here.
private theorem namedDefinitionShape {record : Record Label Bindings}
    (kind : RawNamedPoint record `defineCitizenship.definitionKind)
    (citizen : RawNamedPoint record `defineCitizenship.citizenClass)
    (kindEvidence : DirectModalityWitness kind.node .definition)
    (citizenEvidence : CitedAliasNodeWitness citizen.node definitionWritten written)
    (db : Registry Edition) (s : Selected db citizenKey)
    (recorded : s.record = record) :
    DefinitionLocalShape (kind.attach s recorded).cursor (citizen.attach s recorded).cursor :=
  ⟨(kind.attach s recorded).cursor.modality_fromDirectPayload
      kindEvidence.value .definition kindEvidence.aliases kindEvidence.direct kindEvidence.meaning,
    (citizen.attach s recorded).cursor.head_fromAlias citizenEvidence.base.aliasFlag,
    citizenEvidence.base.aliases,citizenEvidence.base.noDirect,citizenEvidence.base.named,
    citizenEvidence.cited,citizenEvidence.terms,citizenEvidence.base.aliasFlag⟩

-- The actual source certificate packages point *data and field proofs*,
-- not a universal theorem instantiated on a concrete closed record.
private theorem localDefinitionCertificate :
    ∃ (record : Record Label Bindings)
      (root : RawNamedPoint record `defineCitizenship)
      (kind : RawNamedPoint record `defineCitizenship.definitionKind)
      (citizen : RawNamedPoint record `defineCitizenship.citizenClass)
      (_kindEvidence : DirectModalityWitness kind.node .definition)
      (_citizenEvidence : CitedAliasNodeWitness citizen.node definitionWritten written),
      localRecord citizenKey .amended2018 = .ok record ∧
      record.site.matches citizenKey currentRef = true ∧
      (HistoricalCorpus.corpus sources citizenKey currentRef == some record.site) = true ∧
      (record.tree.index.text == record.site.source.quotation) = true ∧
      record = definitionRecord :=
  ⟨definitionRecord,rootPoint,kindPoint,citizenPoint,kindEvidence,citizenEvidence,
    definitionRecordExact,definitionSite,definitionCorpus,definitionText,rfl⟩

private structure RawContiguousPoint (record : Record Label Bindings) (name : Lean.Name) where
  id : Nat
  node : Occurrence Label Bindings
  unique : record.tree.index.terms[name]? = some [id]
  located : record.tree.index.nodes[id]? = some node
  declared : name ∈ node.row.exports
  noSegments : node.row.grammar.segments.filter (·.1 == name) = []

private def RawContiguousPoint.attach {db : Registry Edition} {key : ProvisionId}
    {record : Record Label Bindings} {name : Lean.Name} (p : RawContiguousPoint record name)
    (s : Selected db key) (recorded : s.record = record) : Cursor s :=
  ⟨p.id,p.node,by rw [recorded]; exact p.located⟩

private def originalPoint : RawContiguousPoint originRecord written :=
  ⟨originId,originNode,originUnique,originNodeExact,originDeclared,originNoSegments⟩

private structure OriginLocalShape {db : Registry Edition} {s : Selected db citizenOrigin}
    (origin : Cursor s) : Prop where
  head : origin.head = some origin
  aliases : (origin.node.row.grammar.references.filterMap fun link =>
    match link with | .alias n _ _ => some n | _ => none) = [originWritten]
  noDirect : origin.node.row.value.getD [] = []
  named : origin.node.row.names.contains originWritten = true

private def originShapeRead := checkedAliasNode originalPoint.node originWritten
private theorem originShapeReady : originShapeRead.isSome = true := by decide +kernel
private def originShapeEvidence := originShapeRead.get originShapeReady

private theorem contiguousOriginShape {record : Record Label Bindings}
    (point : RawContiguousPoint record written)
    (evidence : AliasNodeWitness point.node originWritten)
    (db : Registry Edition) (s : Selected db citizenOrigin)
    (recorded : s.record = record) :
    OriginLocalShape (point.attach s recorded) :=
  ⟨(point.attach s recorded).head_fromAlias evidence.aliasFlag,
    evidence.aliases,evidence.noDirect,evidence.named⟩

-- Package the dependent facts with symbolic indices. The application below
-- supplies the same concrete source record and point without checking a
-- dependent tuple constructor against their fully reduced declarations.
private theorem packOriginCertificate
    (record : Record Label Bindings) (point : RawContiguousPoint record written)
    (evidence : AliasNodeWitness point.node originWritten)
    (read : localRecord citizenOrigin .amended2018 = .ok record)
    (site : record.site.matches citizenOrigin currentRef = true)
    (corpus : (HistoricalCorpus.corpus sources citizenOrigin currentRef == some record.site) = true)
    (text : (record.tree.index.text == record.site.source.quotation) = true)
    (exactRecord : record = originRecord) :
    ∃ (record : Record Label Bindings) (point : RawContiguousPoint record written)
      (_evidence : AliasNodeWitness point.node originWritten),
      localRecord citizenOrigin .amended2018 = .ok record ∧
      record.site.matches citizenOrigin currentRef = true ∧
      (HistoricalCorpus.corpus sources citizenOrigin currentRef == some record.site) = true ∧
      (record.tree.index.text == record.site.source.quotation) = true ∧
      record = originRecord :=
  ⟨record,point,evidence,read,site,corpus,text,exactRecord⟩

private theorem localOriginCertificate :
    ∃ (record : Record Label Bindings) (point : RawContiguousPoint record written)
      (_evidence : AliasNodeWitness point.node originWritten),
      localRecord citizenOrigin .amended2018 = .ok record ∧
      record.site.matches citizenOrigin currentRef = true ∧
      (HistoricalCorpus.corpus sources citizenOrigin currentRef == some record.site) = true ∧
      (record.tree.index.text == record.site.source.quotation) = true ∧
      record = originRecord :=
  packOriginCertificate originRecord originalPoint originShapeEvidence originRecordExact
    originSite originCorpusLocal originText rfl

-- Resolve actual registered declaration callbacks separately from any
-- dependent selected cursor. Both aliases use the same full checked source
-- payload, and the genuine historical target is authenticated independently.
private theorem actualCitizenModelsFromWitness (db : Registry Edition)
    (built : HistoricalCorpus.registryFor sources = .ok db)
    (definitionWitness : ProjectedAliasWitness sources citizenKey .amended2018 definitionWritten)
    (originWitness : ProjectedAliasWitness sources citizenOrigin .amended2018 originWritten)
    (samePayload : originWitness.value = definitionWitness.value)
    (bearing : (definitionWitness.value.identity.isSome || definitionWitness.value.referent.isSome) = true)
    (identity : payloadReference definitionWitness.value = .ok (.object citizenIdentity)) :
    ∃ value : SourcePayloadBinding,
      (value.identity.isSome || value.referent.isSome) = true ∧
      payloadReference value = .ok (.object citizenIdentity) ∧
      db.model citizenKey .amended2018 definitionWritten = .ok [value] ∧
      db.model citizenOrigin .amended2018 originWritten = .ok [value] ∧
      db.targets citizenKey .amended2018 written = [(citizenOrigin,written)] := by
  obtain ⟨owners,indexed,_⟩ := Corpus.ownerIndex_complete sources ownerRoster
  obtain ⟨base,modelEq⟩ := Corpus.registryFor_model_usesDeclarations HistoricalCorpus.archive
    articlePreparedWindows.referenceFor? first rest owners indexed db built
  have localModel : db.model citizenKey .amended2018 definitionWritten = .ok [definitionWitness.value] := by
    rw [modelEq]
    exact ProjectedAliasWitness.model base first rest citizenKey .amended2018 definitionWritten
      geometry definitionWitness
  have originModel : db.model citizenOrigin .amended2018 originWritten = .ok [definitionWitness.value] := by
    have checked := ProjectedAliasWitness.model base first rest citizenOrigin .amended2018 originWritten
      geometry originWitness
    rw [samePayload] at checked
    rw [modelEq]
    exact checked
  have actualTargets := Corpus.registryFor_targets_usesDeclarations HistoricalCorpus.archive
    articlePreparedWindows.referenceFor? first rest owners indexed db built citizenKey .amended2018 written
  have targets : db.targets citizenKey .amended2018 written = [(citizenOrigin,written)] :=
    Except.ok.inj (actualTargets.trans actualTarget)
  exact ⟨definitionWitness.value,bearing,identity,localModel,originModel,targets⟩

private theorem actualCitizenModels (db : Registry Edition)
    (built : HistoricalCorpus.registryFor sources = .ok db) :
    ∃ value : SourcePayloadBinding,
      (value.identity.isSome || value.referent.isSome) = true ∧
      payloadReference value = .ok (.object citizenIdentity) ∧
      db.model citizenKey .amended2018 definitionWritten = .ok [value] ∧
      db.model citizenOrigin .amended2018 originWritten = .ok [value] ∧
      db.targets citizenKey .amended2018 written = [(citizenOrigin,written)] :=
  actualCitizenModelsFromWitness db built definitionData originData sharedPayload
    citizenBearing citizenReference

/-- Actual selected defining source and checked citation to the 2018
export occurrence. The original citizenPlan guards (modality and the
same concrete source identity) follow from the normal reader. -/
theorem actualCitizenAvailable :
    ∃ (db : Registry Edition) (selected : Selected db citizenKey)
      (root : Hit selected `defineCitizenship)
      (kind : Hit selected `defineCitizenship.definitionKind)
      (citizen : Hit selected `defineCitizenship.citizenClass),
      HistoricalCorpus.registryFor sources = .ok db ∧
      db.atEdition citizenKey .amended2018 = .ok selected ∧
      query selected `defineCitizenship = .ok root ∧
      query selected `defineCitizenship.definitionKind = .ok kind ∧
      query selected `defineCitizenship.citizenClass = .ok citizen ∧
      selected.record = definitionRecord ∧
      kind.cursor.modality = some .definition ∧
      citizen.cursor.objectId = .ok citizenIdentity := by
  obtain ⟨db,built,refEq,defCorpus,originCorpus,_,records⟩ := actualCitizenRecords
  obtain ⟨record,pRoot,pKind,pCitizen,kindData,citizenData,recordRead,siteCheck,corpusCheck,textCheck,recordExact⟩ :=
    localDefinitionCertificate
  obtain ⟨sourceRecord,pOrigin,originData,sourceRead,sourceSite,sourceCorpus,sourceText,_⟩ :=
    localOriginCertificate
  let ref := currentRef
  have identified : db.reference .amended2018 = some ref := by rw [refEq]; exact currentRefExact
  have definitionRead : db.record citizenKey .amended2018 = .ok record :=
    (records .amended2018).1.trans recordRead
  have originRead : db.record citizenOrigin .amended2018 = .ok sourceRecord :=
    (records .amended2018).2.1.trans sourceRead
  have definitionVerified : verify db citizenKey ref record = true := by
    change verify db citizenKey currentRef record = true
    unfold verify
    rw [defCorpus,siteCheck,corpusCheck,textCheck] <;> rfl
  have originVerified : verify db citizenOrigin ref sourceRecord = true := by
    change verify db citizenOrigin currentRef sourceRecord = true
    unfold verify
    rw [originCorpus,sourceSite,sourceCorpus,sourceText] <;> rfl
  let selected : Selected db citizenKey :=
    ⟨.amended2018,ref,record,identified,definitionRead,definitionVerified⟩
  let target : Selected db citizenOrigin :=
    ⟨.amended2018,ref,sourceRecord,identified,originRead,originVerified⟩
  have chosen := db.atEdition_fromRecord citizenKey .amended2018 ref record
    identified definitionRead definitionVerified
  have targetChosen := select_unique_fromRecord db citizenOrigin .amended2018 ref sourceRecord
    identified originRead originVerified
  have selectedRecord : selected.record = record := rfl
  have targetRecord : target.record = sourceRecord := rfl
  obtain ⟨root,rootBuilt,_⟩ := pRoot.certified selected selectedRecord
  obtain ⟨kind,kindBuilt,kindAttached⟩ := pKind.certified selected selectedRecord
  obtain ⟨citizen,citizenBuilt,citizenAttached⟩ := pCitizen.certified selected selectedRecord
  let originCursor := pOrigin.attach target targetRecord
  have originUnique : target.record.tree.index.terms[written]? = some [originCursor.id] := by
    change target.record.tree.index.terms[written]? = some [pOrigin.id]
    rw [targetRecord]
    exact pOrigin.unique
  have originDeclared : written ∈ originCursor.node.row.exports := pOrigin.declared
  have originNoSegments : originCursor.node.row.grammar.segments.filter (·.1 == written) = [] :=
    pOrigin.noSegments
  obtain ⟨origin,termBuilt,originAttached⟩ := contiguousCertified target written originCursor
    originUnique originDeclared originNoSegments
  have localShape := namedDefinitionShape pKind pCitizen kindData citizenData db selected selectedRecord
  have actualOriginShape : OriginLocalShape origin.origin := by
    rw [originAttached]
    exact contiguousOriginShape pOrigin originData db target targetRecord
  have actualKind : kind.cursor.modality = some .definition := by
    rw [kindAttached]
    exact localShape.modality
  have citizenHead : citizen.cursor.head = some citizen.cursor := by
    rw [citizenAttached]
    exact localShape.head
  have citizenAliases : (citizen.cursor.node.row.grammar.references.filterMap fun link =>
      match link with | .alias n _ _ => some n | _ => none) = [definitionWritten] := by
    rw [citizenAttached]
    exact localShape.aliases
  have citizenNoDirect : citizen.cursor.node.row.value.getD [] = [] := by
    rw [citizenAttached]
    exact localShape.noDirect
  have citizenNamed : citizen.cursor.node.row.names.contains definitionWritten = true := by
    rw [citizenAttached]
    exact localShape.named
  have cited : Link.exported written ∈ citizen.cursor.node.row.grammar.references := by
    rw [citizenAttached]
    exact localShape.cited
  have citizenTerms : (citizen.cursor.node.row.grammar.references.filterMap fun link =>
      match link with | .exported n => some n | _ => none) = [written] := by
    rw [citizenAttached]
    exact localShape.terms
  have citizenAliasFlag : citizen.cursor.node.row.grammar.references.any (fun link =>
      match link with | .alias .. => true | _ => false) = true := by
    rw [citizenAttached]
    exact localShape.aliasFlag
  obtain ⟨value,bearing,valueRef,localModel,originModel,targets⟩ := actualCitizenModels db built
  have compatibleRef (r : CnLaw.Edition.Reference) :
      ¬ (r.instrument == r.instrument && r != r) := by simp
  let link : Reference citizen.cursor written :=
    ⟨citizenOrigin,written,target,origin.origin,origin.segments,cited,targets,rfl,origin.unique,origin.declared⟩
  have linkBuilt : citizen.cursor.resolve written = .ok link :=
    citizen.cursor.resolveIn_fromOccurrence written db (.unique .amended2018 ref)
      citizenOrigin written target origin cited targets targetChosen (compatibleRef ref) rfl termBuilt
  have localPayload := citizen.cursor.semanticPayloads_fromAlias citizen.cursor
    definitionWritten value citizenHead citizenAliases citizenNoDirect citizenNamed localModel
  have originPayload := origin.origin.semanticPayloads_fromAlias origin.origin
    originWritten value actualOriginShape.head actualOriginShape.aliases actualOriginShape.noDirect
    actualOriginShape.named originModel
  have canonicalPayload : link.origin.semanticPayloads = .ok [value] := originPayload
  have reconciled : reconcileReferencePayload value value = .ok value := by
    simp [reconcileReferencePayload,valueRef,bind,Except.bind] <;> rfl
  have actualReference : citizen.cursor.objectReference = .ok (.object citizenIdentity) :=
    (citizen.cursor.objectReference_fromExport written link value value value citizenTerms citizenAliasFlag
      localPayload linkBuilt canonicalPayload bearing bearing reconciled bearing).trans valueRef
  have citizenId : citizen.cursor.objectId = .ok citizenIdentity := by
    simp [Cursor.objectId,actualReference,bind,Except.bind] <;> rfl
  exact ⟨db,selected,root,kind,citizen,built,chosen,rootBuilt,kindBuilt,citizenBuilt,
    recordExact,actualKind,citizenId⟩

private def localCitizenPlan : Option (CompiledCondition Facts) :=
  (compileConditionStatusIndex definitionRecord.tree.index `defineCitizenship).toOption

def citizenFacts (person nationality : FactStatus) : Facts := fun key =>
  if key == `defineCitizenship.person then person
  else if key == `defineCitizenship.nationality then nationality else .undetermined

-- FactStatus has exactly these three constructors. This finite proof
-- interface is independent of the source or the intended binary operation.
private def allFactStatuses : List FactStatus := [.established,.negated,.undetermined]

private theorem memAllFactStatuses (value : FactStatus) : value ∈ allFactStatuses := by
  cases value <;> decide

-- A compiled plan stores a function, so its shape cannot be compared with
-- decidable function equality. For a finite two-observation reader, exhaust
-- its input domain instead. Match the actual plan once, fail if it is absent,
-- and check its own evaluation against the independent expected operation.
private def checkBinaryStatusPlan {Context : Type}
    (plan : Option (CompiledCondition Context))
    (read : FactStatus → FactStatus → Context)
    (expected : FactStatus → FactStatus → FactStatus) : Bool :=
  match plan with
  | none => false
  | some compiled => allFactStatuses.all fun left =>
      allFactStatuses.all fun right => decide (compiled.evaluate (read left right) = expected left right)

-- This is a universal proof from an exhaustive finite certificate, not a
-- sampled test and not a claim of correctness from a list of input names.
private theorem checkBinaryStatusPlan_sound {Context : Type}
    (plan : Option (CompiledCondition Context))
    (read : FactStatus → FactStatus → Context)
    (expected : FactStatus → FactStatus → FactStatus)
    (checked : checkBinaryStatusPlan plan read expected = true)
    (left right : FactStatus) :
    plan.map (fun p => p.evaluate (read left right)) = some (expected left right) := by
  cases plan with
  | none => simp [checkBinaryStatusPlan] at checked
  | some compiled =>
    change allFactStatuses.all (fun l => allFactStatuses.all
      (fun r => decide (compiled.evaluate (read l r) = expected l r))) = true at checked
    have row := List.all_eq_true.mp checked left (memAllFactStatuses left)
    have cell := List.all_eq_true.mp row right (memAllFactStatuses right)
    exact congrArg some (of_decide_eq_true cell)

-- One closed, kernel-checked certificate over the actual source plan. In
-- particular, a missing plan, a different connective, or a loss of unknown
-- evidence cannot satisfy all nine cells. The symbolic theorem below
-- never reduces the source plan with variables in its environment.
private theorem localCitizenPlanChecked :
    checkBinaryStatusPlan localCitizenPlan citizenFacts FactStatus.and = true := by
  decide +kernel

/-- Exact nine-case structural proof from the actual local source record.
Source/citation applicability is checked separately by actualCitizenAvailable. -/
theorem localCitizenPrepared (person nationality : FactStatus) :
    localCitizenPlan.map (fun plan => plan.evaluate (citizenFacts person nationality)) =
      some (person.and nationality) :=
  checkBinaryStatusPlan_sound localCitizenPlan citizenFacts FactStatus.and
    localCitizenPlanChecked person nationality

theorem selectedCitizenPrepared {db : Registry Edition} {selected : Selected db citizenKey}
    (root : Hit selected `defineCitizenship) (recorded : selected.record = definitionRecord)
    (person nationality : FactStatus) :
    (interpret root).toOption.map (fun plan => plan.evaluate (citizenFacts person nationality)) =
      some (person.and nationality) := by
  rw [interpret_status_index,recorded]
  exact localCitizenPrepared person nationality

end CitizenshipRecordCertificate

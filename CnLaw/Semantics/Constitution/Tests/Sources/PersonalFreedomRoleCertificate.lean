-- @audit-tag personal-freedom-role-certificate
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»

open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Objects
open CnLaw.Semantics.Constitution.Tests.Sources
open GeneralPrinciple PersonalFreedom

namespace PersonalFreedomRoleCertificate
private def sources := [article3,article37]
private def procedureKey := article37.key `arrestProtection
private def actorSource := article3.key `stateOrganAccountability

private theorem ownerRoster : ((Corpus.ownerEntries sources).map (·.1.key)).Nodup := by
  decide +kernel

-- Independent typed expectations from the two actual Article 3 source
-- models. The author tree declares these objects; it does not export
-- separate Lean constants for them.
def procuratorateRole : ObjectRef :=
  .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_procuratorate"⟩
def courtRole : ObjectRef :=
  .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_court"⟩

private theorem geometry : declarationGeometryValid sources = true := by decide +kernel

-- Proof data from the actual name-specific declaration projection; not a
-- model or independent legal resolver. Every field is checked below.
private structure AliasProofData where
  resolved : Lean.Name
  localKey : Lean.Name
  target : Lean.Name
  targetResolved : Lean.Name
  value : SourcePayloadBinding

private def aliasProofData (written : Lean.Name) : Option AliasProofData := do
  let resolved ← (projectedModelName sources procedureKey written).toOption
  let [(owner,.alias localKey target .unchanged)] ←
    (projectedModelDefinitions sources procedureKey .amended2018 resolved).toOption | none
  guard (owner == procedureKey)
  let targetResolved ← (projectedModelName sources owner target).toOption
  let [(targetOwner,.atom value)] ←
    (projectedModelDefinitions sources owner .amended2018 targetResolved).toOption | none
  guard (targetOwner == actorSource)
  return ⟨resolved,localKey,target,targetResolved,value⟩

private def procWritten := `arrestProtection.procuratorateOrganization
private def courtWritten := `arrestProtection.courtOrganization
private def procData := (aliasProofData procWritten).get (by decide +kernel)
private def courtData := (aliasProofData courtWritten).get (by decide +kernel)

private theorem aliasModel (base : Registry Edition) (written : Lean.Name) (data : AliasProofData)
    (lookup : projectedModelName sources procedureKey written = .ok data.resolved)
    (alias : projectedModelDefinitions sources procedureKey .amended2018 data.resolved =
      .ok [(procedureKey,.alias data.localKey data.target .unchanged)])
    (targetLookup : projectedModelName sources procedureKey data.target = .ok data.targetResolved)
    (atom : projectedModelDefinitions sources procedureKey .amended2018 data.targetResolved =
      .ok [(actorSource,.atom data.value)])
    (distinct : data.resolved ≠ data.targetResolved) :
    modelFromDeclarations base article3 [article37] procedureKey .amended2018 written = .ok [data.value] :=
  modelFromDeclarations_fromProjectedAliasAtom base article3 [article37] procedureKey procedureKey actorSource
    .amended2018 written data.resolved data.localKey data.target data.targetResolved data.value
    geometry lookup alias targetLookup atom distinct

-- Except has no DecidableEq instance here. A successful Option projection
-- is exactly the original Except.ok, not a weaker success check.
private theorem exactOk {F A : Type} (result : Except F A) (value : A)
    (h : result.toOption = some value) : result = .ok value := by
  cases result with
  | error issue => simp [Except.toOption] at h
  | ok actual => exact congrArg Except.ok (Option.some.inj h)

private theorem procModel (base : Registry Edition) :
    modelFromDeclarations base article3 [article37] procedureKey .amended2018 procWritten =
      .ok [procData.value] :=
  aliasModel base procWritten procData
    (by apply exactOk; decide +kernel) (by apply exactOk; decide +kernel)
    (by apply exactOk; decide +kernel) (by apply exactOk; decide +kernel)
    (by decide +kernel)

private theorem courtModel (base : Registry Edition) :
    modelFromDeclarations base article3 [article37] procedureKey .amended2018 courtWritten =
      .ok [courtData.value] :=
  aliasModel base courtWritten courtData
    (by apply exactOk; decide +kernel) (by apply exactOk; decide +kernel)
    (by apply exactOk; decide +kernel) (by apply exactOk; decide +kernel)
    (by decide +kernel)

-- Same actual named Article 3 declaration, allowing its own scoped lookup key.
private theorem procTarget :
    ((projectedModelName sources actorSource `stateOrganAccountability.procuratorate).toOption.bind
      (fun n => (projectedModelDefinitions sources actorSource .amended2018 n).toOption)) =
      some [(actorSource,.atom procData.value)] := by decide +kernel
private theorem courtTarget :
    ((projectedModelName sources actorSource `stateOrganAccountability.court).toOption.bind
      (fun n => (projectedModelDefinitions sources actorSource .amended2018 n).toOption)) =
      some [(actorSource,.atom courtData.value)] := by decide +kernel

private theorem procBearing : (procData.value.identity.isSome || procData.value.referent.isSome) = true := by
  decide +kernel
private theorem courtBearing : (courtData.value.identity.isSome || courtData.value.referent.isSome) = true := by
  decide +kernel
private theorem procRef : payloadReference procData.value = .ok procuratorateRole := by apply exactOk; decide +kernel
private theorem courtRef : payloadReference courtData.value = .ok courtRole := by apply exactOk; decide +kernel
private theorem procReferent : procData.value.referent = some procuratorateRole := by decide +kernel
private theorem courtReferent : courtData.value.referent = some courtRole := by decide +kernel

private def resolvedReferent (payloads : Except Failure Bindings) : Option ObjectRef := do
  let [payload] ← payloads.toOption | none
  payload.referent

private theorem resolvedReferent_ok (payload : SourcePayloadBinding) :
    resolvedReferent (.ok [payload]) = payload.referent := rfl

/-- The actual alias reader returns the identical whole source payload.
Only the exact source registry witness can supply these model equations. -/
theorem actualAliasPayloads (db : Registry Edition)
    (built : HistoricalCorpus.registryFor sources = .ok db) :
    ∃ (procuratorate court : SourcePayloadBinding),
      db.model procedureKey .amended2018 `arrestProtection.procuratorateOrganization = .ok [procuratorate] ∧
      (procuratorate.identity.isSome || procuratorate.referent.isSome) = true ∧
      payloadReference procuratorate = .ok procuratorateRole ∧
      db.model procedureKey .amended2018 `arrestProtection.courtOrganization = .ok [court] ∧
      (court.identity.isSome || court.referent.isSome) = true ∧
      payloadReference court = .ok courtRole := by
  obtain ⟨owners,indexed,_⟩ := Corpus.ownerIndex_complete sources ownerRoster
  obtain ⟨base,actual⟩ := Corpus.registryFor_model_usesDeclarations HistoricalCorpus.archive
    articlePreparedWindows.referenceFor? article3 [article37] owners indexed db built
  rw [actual]
  exact ⟨procData.value,courtData.value,procModel base,procBearing,procRef,
    courtModel base,courtBearing,courtRef⟩

/-- Preserve the original independent typed referent assertions. -/
theorem actualAliasActors (db : Registry Edition)
    (built : HistoricalCorpus.registryFor sources = .ok db) :
    resolvedReferent (db.model procedureKey .amended2018 `arrestProtection.procuratorateOrganization) =
      some procuratorateRole ∧
    resolvedReferent (db.model procedureKey .amended2018 `arrestProtection.courtOrganization) =
      some courtRole := by
  obtain ⟨owners,indexed,_⟩ := Corpus.ownerIndex_complete sources ownerRoster
  obtain ⟨base,actual⟩ := Corpus.registryFor_model_usesDeclarations HistoricalCorpus.archive
    articlePreparedWindows.referenceFor? article3 [article37] owners indexed db built
  rw [actual]
  change resolvedReferent (modelFromDeclarations base article3 [article37]
    procedureKey .amended2018 procWritten) = some procuratorateRole ∧
    resolvedReferent (modelFromDeclarations base article3 [article37]
      procedureKey .amended2018 courtWritten) = some courtRole
  rw [procModel base,courtModel base]
  simp only [resolvedReferent_ok] <;> exact ⟨procReferent,courtReferent⟩

end PersonalFreedomRoleCertificate

-- @audit-tag personal-freedom-role-certificate
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»

open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Objects
open CnLaw.Semantics.Constitution.Tests.Sources
open GeneralPrinciple PersonalFreedom

namespace PersonalFreedomRoleCertificate
private def sources := [article3,article37]
private def procedureKey := article37.key `arrestProtection
private def actorSource := article3.key `stateOrganAccountability

private theorem ownerRoster : ((Corpus.ownerEntries sources).map (·.1.key)).Nodup := by
  decide +kernel

-- These are source-declaration aliases, not a newly asserted category or
-- a substitute model. The base remains symbolic; neither alias needs any
-- citation lookup or source tree normalization to resolve its declared atom.
private theorem procuratorateAlias (base : Registry Edition) :
    modelFromDeclarations base article3 [article37] procedureKey .amended2018
      `arrestProtection.procuratorateOrganization =
    modelFromDeclarations base article3 [article37] actorSource .amended2018
      `stateOrganAccountability.procuratorate := by rfl

private theorem courtAlias (base : Registry Edition) :
    modelFromDeclarations base article3 [article37] procedureKey .amended2018
      `arrestProtection.courtOrganization =
    modelFromDeclarations base article3 [article37] actorSource .amended2018
      `stateOrganAccountability.court := by rfl

private def resolvedReferent (payloads : Except Failure Bindings) : Option ObjectRef := do
  let [payload] ← payloads.toOption | none
  payload.referent

private theorem procuratorateAtom (base : Registry Edition) :
    resolvedReferent (modelFromDeclarations base article3 [article37] actorSource .amended2018
      `stateOrganAccountability.procuratorate) = some stateOrganAccountability.procuratorate := by rfl

private theorem courtAtom (base : Registry Edition) :
    resolvedReferent (modelFromDeclarations base article3 [article37] actorSource .amended2018
      `stateOrganAccountability.court) = some stateOrganAccountability.court := by rfl

/-- Actual role payloads preserve their Article 3 source declarations. A
foreign or failed registry cannot use these proof equations. -/
theorem actualAliasActors (db : Registry Edition)
    (built : HistoricalCorpus.registryFor sources = .ok db) :
    resolvedReferent (db.model procedureKey .amended2018 `arrestProtection.procuratorateOrganization) =
      some stateOrganAccountability.procuratorate ∧
    resolvedReferent (db.model procedureKey .amended2018 `arrestProtection.courtOrganization) =
      some stateOrganAccountability.court := by
  obtain ⟨owners,indexed,_⟩ := Corpus.ownerIndex_complete sources ownerRoster
  obtain ⟨base,actual⟩ := Corpus.registryFor_model_usesDeclarations HistoricalCorpus.archive
    articlePreparedWindows.referenceFor? article3 [article37] owners indexed db built
  rw [actual,procuratorateAlias,courtAlias]
  exact ⟨procuratorateAtom base,courtAtom base⟩

/-- Whole payload witnesses, including the existing conflict-aware typed
reference projection, for the two actual Article 3 atoms. -/
private theorem procuratoratePayload (base : Registry Edition) :
    ∃ value : SourcePayloadBinding,
      modelFromDeclarations base article3 [article37] actorSource .amended2018
        `stateOrganAccountability.procuratorate = .ok [value] ∧
      (value.identity.isSome || value.referent.isSome) = true ∧
      payloadReference value = .ok stateOrganAccountability.procuratorate := by
  refine ⟨_,rfl,rfl,rfl⟩

private theorem courtPayload (base : Registry Edition) :
    ∃ value : SourcePayloadBinding,
      modelFromDeclarations base article3 [article37] actorSource .amended2018
        `stateOrganAccountability.court = .ok [value] ∧
      (value.identity.isSome || value.referent.isSome) = true ∧
      payloadReference value = .ok stateOrganAccountability.court := by
  refine ⟨_,rfl,rfl,rfl⟩

/-- The actual alias reader returns the identical whole source payload.
This proves both role identities and the normal reader's admissibility. -/
theorem actualAliasPayloads (db : Registry Edition)
    (built : HistoricalCorpus.registryFor sources = .ok db) :
    ∃ (procuratorate court : SourcePayloadBinding),
      db.model procedureKey .amended2018 `arrestProtection.procuratorateOrganization = .ok [procuratorate] ∧
      (procuratorate.identity.isSome || procuratorate.referent.isSome) = true ∧
      payloadReference procuratorate = .ok stateOrganAccountability.procuratorate ∧
      db.model procedureKey .amended2018 `arrestProtection.courtOrganization = .ok [court] ∧
      (court.identity.isSome || court.referent.isSome) = true ∧
      payloadReference court = .ok stateOrganAccountability.court := by
  obtain ⟨owners,indexed,_⟩ := Corpus.ownerIndex_complete sources ownerRoster
  obtain ⟨base,actual⟩ := Corpus.registryFor_model_usesDeclarations HistoricalCorpus.archive
    articlePreparedWindows.referenceFor? article3 [article37] owners indexed db built
  obtain ⟨procuratorate,p,pm,pr⟩ := procuratoratePayload base
  obtain ⟨court,q,qm,qr⟩ := courtPayload base
  rw [actual,procuratorateAlias,courtAlias]
  exact ⟨procuratorate,court,p,pm,pr,q,qm,qr⟩

end PersonalFreedomRoleCertificate

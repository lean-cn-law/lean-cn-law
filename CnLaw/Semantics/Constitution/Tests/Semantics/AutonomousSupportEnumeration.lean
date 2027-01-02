-- @audit-tag autonomous-support-enumeration
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Constitution.«0-Preamble».«011-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLaw.Kernel.Syntax.Tree.Enumeration
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«122-AutonomousSupport»
open CnLaw CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel
open CnLaw.Semantics.Constitution StateInstitution
private def actualKeys : List ObjectId := [⟨"cn.constitution.art122.fiscal"⟩,⟨"cn.constitution.art122.material"⟩,⟨"cn.constitution.art122.technology"⟩]
private def other : ObjectId := ⟨"fixture.additionalSupportMeasure"⟩
#guard Tests.Sources.HistoricalCorpus.supportedEditions.all fun era => (show Option Bool from do
  let db ← (Tests.Sources.HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph01.preamble, CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble, CnLaw.Semantics.Constitution.Preamble.Paragraph06.preamble, CnLaw.Semantics.Constitution.Preamble.Paragraph11.preamble, CnLaw.Semantics.Constitution.GeneralPrinciple.article1, CnLaw.Semantics.Constitution.GeneralPrinciple.article2, CnLaw.Semantics.Constitution.EthnicRelations.article4, CnLaw.Semantics.Constitution.GeneralPrinciple.article30, CnLaw.Semantics.Constitution.StateInstitution.article112, CnLaw.Semantics.Constitution.StateInstitution.article122]).toOption
  let selected ← (db.atEdition (article122.key `ethnicDevelopmentSupport) era).toOption
  let q ← (query selected `ethnicDevelopmentSupport.supportMeans).toOption
  let marker ← (query selected `ethnicDevelopmentSupport.extent).toOption
  let e ← q.cursor.enumeration.toOption
  guard (e.extent == .nonExhaustive && e.extentSource.id == marker.id && e.members.map (·.identity) == actualKeys)
  guard (actualKeys.all fun k => e.membership k (fun _ _ => .negated) == .established)
  guard ([CnLaw.Organization.FactStatus.established,.negated,.undetermined].all fun t =>
    e.membership other (fun scope candidate => if scope == e.scope.identity && candidate == other then t else .undetermined) == t)
  let wrong := selected.record.tree.rows.zipIdx.map fun (r,i) => if i == marker.id then
    {r with grammar.dependency := some .obj} else r
  let tree ← certify wrong
  let override (id : ProvisionId) (epoch : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == selected.record.site.identity && epoch == era then .ok ⟨selected.record.site,tree⟩ else db.record id epoch
  let altered : Registry Edition := {db with record := override}
  let bad ← (altered.atEdition (article122.key `ethnicDevelopmentSupport) era).toOption
  let b ← (query bad `ethnicDevelopmentSupport.supportMeans).toOption
  return tree.index.text == selected.record.tree.index.text && !validate selected selected.record.site wrong &&
    b.cursor.enumeration.toOption.isNone).getD false
-- Abstract legacy residual request and concrete candidate use the same
-- status algebra; closed scopes never gain a candidate through a fact.
#guard (CnLaw.Interpretation.EnumerationExtent.disposition .exhaustive false).assess (fun _ => .established) == .negated
#guard (CnLaw.Interpretation.EnumerationExtent.disposition .nonExhaustive false).assess (fun _ => .undetermined) == .undetermined
#guard (CnLaw.Interpretation.EnumerationExtent.disposition .nonExhaustive true).assess (fun _ => .negated) == .established

-- @audit-tag personal-freedom-availability-diagnostic
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Kernel.Syntax.Tree.Attachments
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Tree.Safeguard
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace Procedure37
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution GeneralPrinciple PersonalFreedom PrivateProperty CitizenshipAndRights

private def picked37 : Option (CompiledCondition Facts) := do
  let db ← (HistoricalCorpus.registryFor [article3,article37]).toOption
  let s ← (db.atEdition (article37.key `arrestProtection) .amended2018).toOption
  let root ← (query s `arrestProtection).toOption
  return (← root.procedure.toOption).plan

-- Closed availability is independently checked by Lean's proof-producing
-- cbv decision tactic. This proves success, not a new interpretation.
private theorem picked37_available : picked37.isSome = true := by decide_cbv

end Procedure37

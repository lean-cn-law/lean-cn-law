-- @audit-tag personal-freedom-projection-diagnostic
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

-- The same source selection, followed only by the canonical condition
-- compiler. The verified procedure is still required to succeed.
private def geometryPicked37 : Option (CompiledCondition Facts) := do
  let db ← (HistoricalCorpus.registryFor [article3,article37]).toOption
  let s ← (db.atEdition (article37.key `arrestProtection) .amended2018).toOption
  let root ← (query s `arrestProtection).toOption
  let (plan,_) ← (interpretLocated root).toOption
  return plan

private theorem picked37_projection (available : picked37.isSome = true) :
    picked37 = geometryPicked37 := by
  unfold picked37 geometryPicked37 at available ⊢
  generalize (HistoricalCorpus.registryFor [article3,article37]).toOption = database
    at available ⊢
  cases database with
  | none => simp [bind, Option.bind] at available
  | some db =>
    simp only [bind, Option.bind] at available ⊢
    generalize (db.atEdition (article37.key `arrestProtection) .amended2018).toOption = choice
      at available ⊢
    cases choice with
    | none => simp [bind, Option.bind] at available
    | some selected =>
      simp only [bind, Option.bind] at available ⊢
      generalize (query selected `arrestProtection).toOption = rootChoice
        at available ⊢
      cases rootChoice with
      | none => simp [bind, Option.bind] at available
      | some root =>
        simp only [bind, Option.bind] at available ⊢
        cases accepted : root.procedure with
        | error issue => simp [accepted, bind, Option.bind, Except.toOption] at available
        | ok p =>
          have exactPlan := root.procedure_plan_projection p accepted
          cases found : interpretLocated root with
          | error issue => simp [found] at exactPlan
          | ok pair =>
            rcases pair with ⟨plan,locations⟩
            have same : plan = p.plan := by simpa [found, Except.map] using exactPlan
            simp [accepted, found, same, bind, Option.bind, Except.toOption]

end Procedure37

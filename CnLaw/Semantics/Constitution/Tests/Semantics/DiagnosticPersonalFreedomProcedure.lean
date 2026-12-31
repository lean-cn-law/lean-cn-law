-- @audit-tag personal-freedom-procedure-proof-diagnostic























































































































































































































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

private def read37 (a b c d : FactStatus) : Facts := fun key =>
  if key == `arrestProtection.procuratorateApproval then a
  else if key == `arrestProtection.procuratorateDecision then b
  else if key == `arrestProtection.courtDecision then c
  else if key == `arrestProtection.publicSecurityExecution then d
  else .undetermined

private def each37 (p : FactStatus → Bool) : Bool :=
  p .established && p .negated && p .undetermined

private theorem each37_true {p : FactStatus → Bool} (h : each37 p = true)
    (v : FactStatus) : p v = true := by
  simp only [each37,Bool.and_eq_true] at h
  cases v <;> simp_all

-- Reduce and identify the actual selected source program once with
-- arbitrary observations. The subsequent finite algebra does not repeat
-- source registration, selection or procedure validation for each case.
private theorem prepared37 (a b c d : FactStatus) :
    (picked37.map fun plan => plan.evaluate (read37 a b c d)) =
      some ((a.or (b.or c)).and d).not := by
  change some (((a.or b).or c).and d).not = some ((a.or (b.or c)).and d).not
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem verified37 : (each37 fun a => each37 fun b => each37 fun c => each37 fun d =>
    decide ((picked37.map fun plan => plan.evaluate (read37 a b c d)) =
      some ((a.or (b.or c)).and d).not)) = true := by
  simp only [each37, prepared37, decide_true, Bool.true_and]

private theorem compiled37 (a b c d : FactStatus) :
    (picked37.map fun plan => plan.evaluate (read37 a b c d)) =
      some ((a.or (b.or c)).and d).not :=
  of_decide_eq_true (each37_true (each37_true (each37_true (each37_true verified37 a) b) c) d)

end Procedure37

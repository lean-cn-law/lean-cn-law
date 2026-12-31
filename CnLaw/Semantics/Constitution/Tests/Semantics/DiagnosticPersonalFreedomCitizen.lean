-- @audit-tag personal-freedom-citizen-proof-diagnostic























































































































































































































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
private def each37 (p : FactStatus → Bool) : Bool :=
  p .established && p .negated && p .undetermined

private theorem each37_true {p : FactStatus → Bool} (h : each37 p = true)
    (v : FactStatus) : p v = true := by
  simp only [each37,Bool.and_eq_true] at h
  cases v <;> simp_all

private def citizenPlan : Option (CompiledCondition Facts) := do
  let db ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article13,article33]).toOption
  let s ← (db.atEdition (article33.key `defineCitizenship) .amended2018).toOption
  let root ← (query s `defineCitizenship).toOption
  let kind ← (query s `defineCitizenship.definitionKind).toOption
  let citizen ← (query s `defineCitizenship.citizenClass).toOption
  guard (kind.cursor.modality == some .definition &&
    (← citizen.cursor.objectId.toOption).key == "cn.constitution.citizen")
  (interpret root).toOption

private def eligibility (person nationality : FactStatus) : Option FactStatus :=
  citizenPlan.map fun plan => plan.evaluate fun key =>
    if key == `defineCitizenship.person then person
    else if key == `defineCitizenship.nationality then nationality else .undetermined

private theorem preparedCitizen37 (person nationality : FactStatus) :
    eligibility person nationality = some (person.and nationality) := by
  -- The source compiler, not the expected truth table, decides operand order.
  first
  | change some (person.and nationality) = some (person.and nationality)
  | change some (nationality.and person) = some (person.and nationality)
  cases person <;> cases nationality <;> rfl

private theorem citizen37 (person nationality : FactStatus) :
    eligibility person nationality = some (person.and nationality) := by
  have h : (each37 fun x => each37 fun y =>
      decide (eligibility x y = some (x.and y))) = true := by
    simp only [each37, preparedCitizen37, decide_true, Bool.true_and]
  exact of_decide_eq_true (each37_true (each37_true h person) nationality)

end Procedure37

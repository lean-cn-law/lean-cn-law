import CnLaw.Kernel.Normative.RulePair

namespace CnLaw.Syntax
open CnLaw.Organization

/-- Read evidence for a member of the selected source binding. The caller
supplies the meaning of absence, since some source lists leave cases open. -/
def Observation.onMember [BEq Member] (members : List Member) (requested : Member)
    (read : Member → FactStatus) (outside : FactStatus := .negated) : FactStatus :=
  if members.contains requested then read requested else outside

/-- The selected rule supplies both its scope members and applicability.
A request outside a closed scope cannot be established by case evidence.
Keep the rule application transparent to the authoring dependency check. -/
abbrev Observation.ruleOnMember [BEq Member] (rule : RulePair.Rule Facts Effect FactStatus)
    (members : Effect → List Member) (requested : Member)
    (facts : Member → Facts) : FactStatus :=
  Observation.onMember (members rule.effect) requested (fun member => rule.activeStatus (facts member))

/-- Applicability, procedural evidence, and fulfilled performance retain
their own results, even when the remaining inputs describe the same occurrence. -/
def Observation.fulfillment (duty procedure performance : FactStatus) :
    FactStatus × FactStatus × FactStatus :=
  (duty, procedure, duty.and (procedure.and performance))

end CnLaw.Syntax

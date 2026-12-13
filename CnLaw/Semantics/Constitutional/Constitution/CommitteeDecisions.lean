import CnLaw.Semantics.Constitutional.Constitution.InstitutionalPowers

/-! Art. 67(18–22) in 2018, formerly (17–21) in 2004.
Only the Standing Committee's constitutional competence to decide is modeled. -/
namespace CnLaw.Semantics.Constitution.CommitteeDecisions
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

inductive Area where
  | nationwide | individualProvince | individualAutonomousRegion | individualMunicipality | subprovincial
  deriving DecidableEq, Repr

inductive Decision where
  | specialPardon | generalMobilization | partialMobilization | emergency (area : Area)
  | declarationOfWarState
  deriving DecidableEq, Repr

/-- The treaty input is the externally established necessity of fulfilling
the particular international treaty for mutual prevention of aggression. -/
def authority (actor : OrgId) (d : Decision) (recess armedInfringement treatyNecessity : FactStatus) :=
  if actor != npcscOrgId then .negated else
  match d with
  | .declarationOfWarState => recess.and (armedInfringement.or treatyNecessity)
  | .emergency .subprovincial => .negated
  | _ => .established

/-- Art. 67's residual refers to a separate NPC grant. The caller supplies
a verified archive. A missing or nonmatching instrument supplies no conclusion;
the kernel evaluates matching evidence against time, matter, territory and conditions. -/
def assessOtherPower (archive : List AuthorityGrant) (orgs : List OrgRecord)
    (id : String) (request : AuthorityRequest) : Option AuthorityDecision := do
  let g ← resolveGrantById archive id
  guard (request.actor == npcscOrgId && g.grantee == npcscOrgId && g.grantor == some npcOrgId)
  return evaluateAuthority orgs g request

end CnLaw.Semantics.Constitution.CommitteeDecisions

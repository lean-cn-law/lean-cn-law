import CnLaw.Semantics.Constitutional.Constitution.ListedPowers
import CnLaw.Semantics.Constitutional.Legislation.Conflict

/-! Constitution 67(5,7,8), retained in the 2004 and 2018 amended texts. -/
namespace CnLaw.Semantics.Constitution.CommitteeReview
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.ListedPowers CnLaw.Semantics.Legislation

/-- A proposed adjustment to the specified plan or budget. Each status concerns
that same proposal. Actual review, approval and their legal effects are separate. -/
def adjustment (actor : OrgId) (action : Action) (subject : Subject)
    (recess duringExecution necessary partialChange : FactStatus) : FactStatus :=
  FactStatus.all [.ofBool (actor == npcscOrgId && (action == .examine || action == .approve) &&
    (subject == .developmentPlan || subject == .stateBudget)), recess, duringExecution, necessary, partialChange]

inductive Issuer where
  | stateCouncil | provincialLevelStatePowerOrgan | other
  deriving DecidableEq, Repr

inductive Instrument where
  | regulation (kind : Kind) | decision | order | resolution
  deriving DecidableEq, Repr

/-- Express comparator classes for the issuing authority and instrument in
67(7–8). The provincial class covers organs of state power of provinces,
autonomous regions and municipalities directly under the central government. -/
def grounds : Issuer → Instrument → List Kind
  | .stateCouncil, .regulation .administrativeRegulation
  | .stateCouncil, .decision | .stateCouncil, .order => [.constitution,.law]
  | .provincialLevelStatePowerOrgan, .regulation .localRegulation
  | .provincialLevelStatePowerOrgan, .resolution => [.constitution,.law,.administrativeRegulation]
  | _, _ => []

/-- Conflict evidence concerns the same issued instrument and an applicable
source of each listed class. One established conflict suffices for this ground. -/
def revocation (actor : OrgId) (issuer : Issuer) (instrument : Instrument)
    (conflict : Kind → FactStatus) : FactStatus :=
  (FactStatus.ofBool (actor == npcscOrgId)).and
    ((grounds issuer instrument).foldl (fun found k => found.or (conflict k)) .negated)

end CnLaw.Semantics.Constitution.CommitteeReview

import CnLaw.Kernel.Organization

/-! Queries over the legacy day-precision organization and territory archives.
Only the archive lookup uses the legal day. Case evidence may vary between
two instants in the same day; the caller provides the legal calendar.
-/

namespace CnLaw.Organization.ArchiveAt

open CnLaw.TemporalValidity

def organization (clock : EditionClock Instant) (instant : Instant)
    (rows : List OrgRecord) (id : OrgId) : OrgLookup :=
  resolveOrgAt rows id (clock.legalDay instant)

def territory (clock : EditionClock Instant) (instant : Instant)
    (rows : List TerritoryRecord) (id : TerritoryId) : TerritoryLookup :=
  resolveTerritoryAt rows id (clock.legalDay instant)

def code (clock : EditionClock Instant) (instant : Instant)
    (rows : List TerritoryCodeRecord) (id : TerritoryCode) : CodeLookup :=
  resolveCodeAt rows id (clock.legalDay instant)

def relation (clock : EditionClock Instant) (instant : Instant)
    (rows : List TerritoryRelation) (subject : TerritoryId) (kind : TerritoryRelationKind)
    (object : TerritoryId) : TerritoryAnchor :=
  resolveTerritoryRelationAt rows subject kind object (clock.legalDay instant)

def anchor (clock : EditionClock Instant) (instant : Instant)
    (rows : List TerritoryRecord) (relations : List TerritoryRelation) (ref : TerritoryRefMode) :
    TerritoryAnchor :=
  territoryRefAnchored rows relations ref (clock.legalDay instant)

def organizationalRelation (clock : EditionClock Instant) (instant : Instant)
    (rows : List OrgRelation) (subject : OrgId) (kind : OrgRelationKind) (object : OrgId) : Bool :=
  hasActiveRelationAt rows subject kind object (clock.legalDay instant)

def delegation (clock : EditionClock Instant) (instant : Instant)
    (links : List DelegationLink) (orgs : List OrgRecord) (grant : AuthorityGrant)
    (actor : OrgId) (matter : String) : Bool :=
  hasDelegationChain links orgs grant actor matter (clock.legalDay instant)

/-- A legacy archive stores dates, but the request's evidence is determined
at the exact instant. Override any day on the compatibility shape so the
query cannot accidentally borrow the day from another request. -/
def authority (clock : EditionClock Instant) (instant : Instant)
    (orgs : List OrgRecord) (grant : AuthorityGrant)
    (evidenceAt : Instant → AuthorityRequest) (links : List DelegationLink := []) :
    AuthorityDecision :=
  evaluateAuthority orgs grant { evidenceAt instant with day := clock.legalDay instant } links

def authorityWithTerritories (clock : EditionClock Instant) (instant : Instant)
    (orgs : List OrgRecord) (territories : List TerritoryRecord) (relations : List TerritoryRelation)
    (grant : AuthorityGrant) (evidenceAt : Instant → AuthorityRequest)
    (links : List DelegationLink := []) : AuthorityDecision :=
  evaluateAuthorityWithTerritories orgs territories relations grant
    { evidenceAt instant with day := clock.legalDay instant } links

end CnLaw.Organization.ArchiveAt

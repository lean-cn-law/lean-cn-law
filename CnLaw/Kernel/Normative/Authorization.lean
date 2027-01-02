import CnLaw.Kernel.Entity.Organization
import CnLaw.Kernel.Interpretation.Model

/-! # Authorization at a supplied instant

A constitutional source of power is not itself the authorization for a
particular act. The caller provides each legal link and its conditions.
The same request is tested at every hop. No authority follows just from
holding a position, and evaluating a request does not perform the act.
-/

namespace CnLaw.Authorization

open CnLaw.Organization CnLaw.LawSource

/-- A claim about the ultimate source, scoped to a legal order. -/
structure Origin (LegalOrder Holder : Type) where
  order : LegalOrder
  holder : Holder
  source : SourceText

/-- The condition may check the instant, source applicability, scope, and
evidence of the specific document or conduct. A missing fact stays pending. -/
structure Step (Instant Principal Matter : Type) where
  grantor : Principal
  grantee : Principal
  source : SourceText
  permits : Instant → Matter → FactStatus

structure Chain (Instant LegalOrder Holder Principal Matter : Type) where
  origin : Origin LegalOrder Holder
  /-- The legal reading granting the power supplies its holder and the
  check for this exercise. No separate, independently chosen start source. -/
  power : LegalModel (Principal × (Instant → Matter → FactStatus))
  steps : List (Step Instant Principal Matter)

private def follow {Instant Principal Matter : Type} [DecidableEq Principal]
    (sourceInForce : SourceText → Instant → FactStatus)
    (instant : Instant) (matter : Matter) (target : Principal) :
    Principal → List (Step Instant Principal Matter) → FactStatus
  | current, [] => FactStatus.ofBool (decide (current = target))
  | current, step :: rest =>
    if current = step.grantor then
      (sourceInForce step.source instant).and
        ((step.permits instant matter).and (follow sourceInForce instant matter target step.grantee rest))
    else .negated

/-- Confirm that the stated chain ends at the exercising principal.
Credential evidence is a separate requirement; it cannot create a grant.
A mismatched legal order cannot supply this chain. -/
def Chain.assess {Instant LegalOrder Holder Principal Matter : Type}
    [DecidableEq LegalOrder] [DecidableEq Principal]
    (chain : Chain Instant LegalOrder Holder Principal Matter) (order : LegalOrder)
    (sourceInForce : SourceText → Instant → FactStatus) (instant : Instant) (actor : Principal) (matter : Matter)
    (credential : FactStatus) : FactStatus :=
  if chain.origin.order = order then
    FactStatus.all [sourceInForce chain.origin.source instant, sourceInForce chain.power.reading.source instant,
      chain.power.expected.2 instant matter,
      follow sourceInForce instant matter actor chain.power.expected.1 chain.steps, credential]
  else .negated

end CnLaw.Authorization

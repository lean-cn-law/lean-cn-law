import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Reference.Competition.Deadline

namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Syntax.NodeCompetition
variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- An actual deadline belongs to a concrete order, recipient and matter,
not a later observation. Several later observations can read the same
deadline; another order on the same day cannot. These identifiers are
supplied as case evidence, not inferred from statutory class words. -/
structure DeadlineOrderInstance where
  order : DatedOccurrenceKey Ymd
  recipient : ObjectId
  matter : ObjectId
  deriving DecidableEq

/-- Reuse the same fact identity and unique typed observation reader for
an actual ascertained due date, with source role independent of Boolean
performance observations. -/
def ExpiredDeadline.dateKey [DecidableEq E] (p : ExpiredDeadline s)
    (order : DeadlineOrderInstance) : Except Failure (FactKey DeadlineOrderInstance) := do
  let selected ← db.exactSource (.unique s.edition s.ref) s.record.site.source
  unless selected == s.record.site do throw .wrongSource
  let governor ← p.source.governor.predicateOccurrence
  return ⟨selected,p.source.marker.id,order,.specifiedDeadlineDate governor p.source.content.id⟩

/-- Evaluate factual expiry from one externally established due date and
an independently supplied observation time. The existing calendar checker
handles chronology and closing time. This neither certifies that the
order was lawful nor adopts a competing interpretation. -/
def ExpiredDeadline.overdueStatus [DecidableEq E] (p : ExpiredDeadline s)
    (order : DeadlineOrderInstance) (observation : DeadlineObservation)
    (dates : List (FactKey DeadlineOrderInstance × Ymd)) : Except Failure FactStatus := do
  let due ← p.dateKey order
  return (specifiedDeadlineStatus observation (some order.order.instant) (observed dates due)).not

theorem ExpiredDeadline.overdue_missing [DecidableEq E] (p : ExpiredDeadline s)
    (order : DeadlineOrderInstance) (observation : DeadlineObservation)
    (due : FactKey DeadlineOrderInstance) (selected : p.dateKey order = .ok due)
    (dates : List (FactKey DeadlineOrderInstance × Ymd))
    (missing : observed dates due = none) :
    p.overdueStatus order observation dates = .ok .undetermined := by
  simp only [ExpiredDeadline.overdueStatus,selected]
  change Except.ok ((specifiedDeadlineStatus observation (some order.order.instant)
    (observed dates due)).not) = Except.ok FactStatus.undetermined
  rw [missing]
  rfl

end CnLaw.Syntax.Static

import CnLaw.Kernel.Syntax.Source.Program
import CnLaw.Kernel.Temporal.BoundarySweep

/-! Source ordinal windows use the same event sweep as the legal edition
clock, but their ordinals are not dates and do not authenticate editions.
This index stores actual input rows, not versioned syntax or cached
reference-resolution results. -/
namespace CnLaw.Syntax.Static

structure SourceScopeIndex (Value : Type) where
  private mk ::
  domainSize : Nat
  private boundaries : TemporalBoundary.Boundaries Value Nat

/-- One start/end pair per actual closed source window. The original row
ordinal, not its value, controls multiplicity and order in each snapshot. -/
def SourceScopeIndex.prepare (size : Nat) (rows : List (Interval × Value)) :
    Option (SourceScopeIndex Value) := do
  guard (size > 0)
  let mut events : List (TemporalBoundary.Event Value Nat) := []
  for ((window,value),ordinal) in rows.zipIdx do
    guard (window.first ≤ window.last && window.last < size)
    events := ⟨window.first,ordinal,value,true⟩ :: events
    events := ⟨window.last + 1,ordinal,value,false⟩ :: events
  return ⟨size,TemporalBoundary.sweep events⟩

def SourceScopeIndex.boundaryCount (index : SourceScopeIndex Value) : Nat :=
  index.boundaries.size

structure SourceScopeRun (Value : Type) where
  scope : Interval
  active : List Value

/-- Select the actual interval of the relevant name/row roster. The run
can span any number of unrelated registered amendments; its bounds do
not certify independent archive metadata or a cross-source reference. -/
def SourceScopeIndex.runAt (index : SourceScopeIndex Value) (ordinal : Nat) :
    Option (SourceScopeRun Value) := do
  guard (ordinal < index.domainSize)
  let chosen := TemporalBoundary.selectionAt index.boundaries ordinal
  let scope : Interval := ⟨chosen.first.getD 0,
    (chosen.next.getD index.domainSize) - 1⟩
  return ⟨scope,chosen.active.toList.map Prod.snd⟩

/-- Unknown ordinal is distinct from a valid empty source scope. -/
def SourceScopeIndex.activeAt (index : SourceScopeIndex Value) (ordinal : Nat) :
    Option (List Value) :=
  (index.runAt ordinal).map (·.active)

end CnLaw.Syntax.Static

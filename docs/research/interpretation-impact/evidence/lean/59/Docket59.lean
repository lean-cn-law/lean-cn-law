import Except59
import Roles59
namespace Docket59
open Except59
variable {I : Type}
structure FileFacts (I : Type) where
  similar : I → Bool
  entered : I → Bool
  found : I → Bool
  guiding : I → Bool
  conflicts : I → Bool
  replaced : I → Bool
  actor : I → Bool
  invoked : I → Bool

-- Narrow outputs. A negative flag only rules out this particular route.
def link (x : FileFacts I) : Except59.File I where
  inScope := fun i => x.similar i && x.entered i && x.found i && x.guiding i
  collision := x.conflicts
  replaced := x.replaced
  offeredAsGround := fun i => x.guiding i && x.actor i && x.invoked i

def flags (x : FileFacts I) (i : I) := view (link x) i

theorem coordinate (x : FileFacts I) (i : I) :
    ((flags x i).1 = true ↔ x.similar i = true ∧ x.entered i = true ∧ x.found i = true ∧
        x.guiding i = true ∧ x.conflicts i = false ∧ x.replaced i = false) ∧
    ((flags x i).2 = true ↔ x.guiding i = true ∧ x.actor i = true ∧ x.invoked i = true) := by
  simp [flags,view,link,meaning,and_assoc]

theorem nonGuide (x : FileFacts I) (i : I) (h : x.guiding i = false) :
    flags x i = (false,false) := by simp [flags,link,view,h,applies,Reading59.branch,fact]

def files (six a : Bool) : FileFacts Bool :=
  ⟨fun _ => true,fun _ => true,fun _ => true,
   fun i => six || !i,fun i => six && i == a,fun _ => false,
   fun _ => true,fun i => six || i || a⟩
def two (x : FileFacts Bool) := (flags x false,flags x true)
theorem twoIssues :
    two (files true true) = ((true,true),(false,true)) ∧
    two (files true false) = ((false,true),(true,true)) ∧
    two (files false true) = ((true,true),(false,false)) ∧
    two (files false false) = ((true,false),(false,false)) := by decide

def related (s e : I → Bool) (pool : List I) := pool.any (fun i => s i && e i)
theorem shared (s e : I → Bool) (pool : List I) :
    related s e pool = true ↔ ∃ i ∈ pool, s i = true ∧ e i = true := by
  simp [related]
theorem lostKey :
    let s := Bool.not
    let e := id (α := Bool)
    let pool := [false,true]
    pool.any s = true ∧ pool.any e = true ∧ related s e pool = false := by decide

def sameTarget (q : Fin 2 → Nat) :=
  Roles59.readBit q (fun i : Fin 0 => i.elim0) (0,.inl 1)
theorem needsOtherCase (q : Fin 2 → Nat) :
    sameTarget q = true ↔ q 0 = q 1 := by
  by_cases h : q 0 = q 1 <;> simp [sameTarget,Roles59.readBit,Roles59.envOf,h]

def comparable (q : Fin 2 → Nat) (prior : Bool) :=
  if sameTarget q then some prior else none
theorem notATransfer (q : Fin 2 → Nat) (h : q 0 ≠ q 1) (prior : Bool) :
    comparable q prior = none := by simp [comparable,needsOtherCase,h]
end Docket59
#print axioms Docket59.coordinate
#print axioms Docket59.nonGuide
#print axioms Docket59.twoIssues
#print axioms Docket59.shared
#print axioms Docket59.lostKey
#print axioms Docket59.needsOtherCase
#print axioms Docket59.notATransfer

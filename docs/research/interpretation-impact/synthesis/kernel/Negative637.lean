import Carry637

namespace Joint637.Examples
open Events S6

/- Two root roles. The open file allows either one or two sources. -/
def dossier (linked : Bool) : File Bool := ⟨fun _ _ => linked = true,fun _ _ => False⟩
def dep (e i : Bool) := e = i
def full (_ : Bool) := True
def failure (_ : Unit) (_ : Bool) := True

theorem identicalFault (l : Bool) : faithful (dossier l) dep full failure := by
  constructor
  · intro j
    exact ⟨full,⟨fun _ _ _ _ => trivial,fun _ _ f => f.elim⟩,
      fun e _ _ => ⟨e,rfl,trivial⟩⟩
  · exact fun _ _ => ⟨some (),fun _ _ _ => ⟨(),rfl,trivial⟩⟩

theorem lossOfIdentity {W : Type} (k : Nat) (d : W → Prop)
    (r : Bool → W → Prop) (w : W) :
    ((dossier false).Possible k dep d r full w ↔
      (dossier true).Possible k dep d r full w) ∧
    (dossier false).Valid Eq ∧ ¬(dossier true).Valid Eq := by
  have eq (b : Bool) := may (dossier b) dep full failure (fun _ _ h => h.elim)
    (identicalFault b) k d r w
  refine ⟨(eq false).trans (eq true).symm,?_,?_⟩
  · exact ⟨⟨fun _ => rfl,Eq.symm,Eq.trans⟩,
      fun _ _ e => (Bool.false_ne_true e).elim, fun _ _ h => h.elim⟩
  · intro h
    exact Bool.false_ne_true (h.2.1 false true rfl)

def blanket : Screen Bool Unit := ⟨fun _ => True,fun x => x = true,fun _ _ => False⟩
theorem overreject :
    blanket.counter.covers (fun _ => True) ∧ ¬blanket.exactOn (fun _ => True) := by
  exact ⟨fun _ _ => ⟨(),trivial,fun h => h⟩,fun h => (h true trivial).mpr rfl () trivial⟩

/- Removing a shortcut in a changed domain can be necessary even if all
   probe rows and the rule stay fixed. -/
def two (lock : Bool) : Screen (Bool × Bool) Bool :=
  ⟨fun x => lock = true → x.1 = x.2,fun x => x.1 = true ∧ x.2 = true,
    fun x i => (if i then x.2 else x.1) = true⟩
def first : Pick Bool := fun i => i = false

theorem changedDomain : (two true).exactOn first ∧ ¬(two false).exactOn first := by
  constructor
  · intro x same
    constructor
    · intro h
      have p : x.1 = true := h false rfl
      exact ⟨p,(same rfl).symm.trans p⟩
    · rintro ⟨h,_⟩ i rfl
      exact h
  · intro h
    have q := (h (true,false) (fun u => nomatch u)).mp (by rintro i rfl; rfl)
    exact Bool.false_ne_true q.2
end Joint637.Examples

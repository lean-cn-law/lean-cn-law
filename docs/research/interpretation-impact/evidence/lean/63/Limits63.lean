import Direction63

/-!
Directed and ordinary finite determination can differ even with a
private positive atom for every state. Counterexample from the cross-read.
-/
namespace Limits63
open Direction63 Margins63

abbrev X := Fin 3 × Nat
def pos (a : X) := a.1.val = 0
def idOf (a : X) := 2+3*a.2+a.1.val
def obs (a : X) (i : Nat) : Bool :=
  if i = 0 then decide (a.1.val ≠ 1)
  else if i = 1 then decide (a.1.val = 2)
  else decide (i = idOf a)

theorem own (a b) : obs b (idOf a) = true ↔ a = b := by
  have p : idOf a ≠ 0 := by unfold idOf; omega
  have q : idOf a ≠ 1 := by unfold idOf; omega
  rw [obs,ite_eq_right p,ite_eq_right q,decide_eq_true_eq]
  unfold idOf
  constructor
  · intro h
    exact Prod.ext (Fin.ext (by omega)) (by omega)
  · rintro rfl
    rfl

theorem two : PeerB63.Uniform obs pos := by
  refine ⟨2,fun x y h => ?_⟩
  have u := h 0 (by decide)
  have v := h 1 (by decide)
  simp [obs] at u v
  apply propext
  unfold pos
  omega

def middle (k : Nat) : X := (0,k)
def down (k : Nat) : X := (1,k)
def up (k : Nat) : X := (2,k)
def headBit (i : Nat) := decide (i = 0)
def noneAt (_ : Nat) := false

theorem forward : Mixed obs pos headBit := by
  intro n
  refine ⟨middle n,up n,rfl,by simp [pos,up],?_,?_⟩
  · intro i m h
    have := List.mem_range.mp m
    by_cases k : i = 0
    · simp [headBit,k]
    · simp [obs,k,middle,idOf] at h
      have := of_decide_eq_true h.2
      omega
  · intro i _ h
    simp [headBit] at h
    simp [h,obs,up]

theorem backward : Mixed obs (fun x => ¬pos x) noneAt := by
  intro n
  refine ⟨down n,middle n,by simp [pos,down],fun a => a rfl,?_,fun _ _ h => by contradiction⟩
  intro i m h
  have := List.mem_range.mp m
  simp [obs,down,idOf] at h
  have := of_decide_eq_true h.2.2
  omega

theorem neither :
    PeerB63.Uniform obs pos ∧
    (∀ a b, obs b (idOf a) = true ↔ a = b) ∧
    ¬ PeerC63.Gen (fun x i => obs x i = true) pos ∧
    ¬ PeerC63.Gen (fun x i => obs x i = true) (fun x => ¬pos x) :=
  ⟨two,own,(directed ..).mpr ⟨_,forward⟩,(directed ..).mpr ⟨_,backward⟩⟩

/- Local checks may all have nontrivial neighbours and still miss a
disagreement. Think of the raw triples (x.1, x.1, x.2). -/
abbrev Pt := Bool × Bool
def neighbour (x y : Pt) := x.1 = y.1 ∧ x.2 ≠ y.2
def label (x : Pt) (b : Bool) := x.1 = b
def view (_ : Pt) : Unit := ()

theorem disconnected :
    (∀ x, ∃ y, neighbour x y) ∧ PeerA63.LocalOK view neighbour label ∧
    ¬ PeerA63.Enough view label := by
  refine ⟨fun x => ⟨(x.1,!x.2),rfl,by simp⟩,?_,?_⟩
  · intro x y h _ b
    simp only [label,h.1]
  · intro h
    exact Bool.false_ne_true ((h (false,false) (true,false) rfl true).mpr rfl)
end Limits63

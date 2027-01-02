import Address59
import Fixed59
namespace Choice59
open Surface59 Mask59 Share59 Restore59 Address59 Axis59 Search59 Log59
def Resolves (p : Policy) (l s r : Txt) :=
  ∀ f, atCut l s r f → run p (key f).1 (key f).2 = key f
theorem equivalent (p : Policy) (l s r : Txt) :
    Resolves p l s r ↔ Solves p 0 l.length 0 r.length := by
  constructor
  · intro h i j _ l1 _ r1
    rw [Nat.zero_add] at l1 r1
    obtain ⟨hit,val⟩ := coordinates l s r i j l1 r1
    have := h _ hit
    rwa [val] at this
  · intro h f loc
    obtain ⟨n,m,_⟩ := allCoordinates loc
    exact h _ _ (by omega) (by omega) (by omega) (by omega)
theorem price (l s r : Txt) (hl : l ≠ []) (hr : r ≠ []) :
    let n := l.length
    let m := r.length
    (rectangle l s r).length = n*m ∧
    Resolves (optimal n m) l s r ∧ depth (optimal n m) = lg n + lg m ∧
    (∀ p, Resolves p l s r → depth (optimal n m) ≤ depth p) ∧
    Fixed59.Selects (Fixed59.cuts n) (Fixed59.cuts m) n m ∧
    (∀ q w, Fixed59.Selects q w n m → (n-1)+(m-1) ≤ q.length+w.length) := by
  have n := List.length_pos_iff.mpr hl
  have m := List.length_pos_iff.mpr hr
  obtain ⟨a,b,c⟩ := optimum _ _ n m
  have d := Fixed59.minimum _ _ n m
  exact ⟨size l s r,(equivalent _ _ _ _).mpr a,b,
    fun p h => c p ((equivalent _ _ _ _).mp h),d.1,d.2.2⟩

theorem recovered {l s r : Txt} {ss : List Txt} (ok : s ∈ ss) (n : s ≠ [])
    {f : Frame} (h : atCut l s r f) :
    let a := run (optimal l.length r.length) (key f).1 (key f).2
    let u := frame l s r a.1 a.2
    let text := l ++ (s ++ r)
    u = f ∧ u ∈ frames ss text ∧
      chars text (left u) 0 = f.pre ++ f.x ++ f.tailPart ∧
      chars text (right u) 0 = f.pre ++ (f.y ++ f.tailPart) := by
  obtain ⟨i,j,e⟩ := allCoordinates h
  have r1 := (equivalent _ l s r).mpr (optimum _ _ (by omega) (by omega)).1 _ h
  have m := extracted ok n h
  dsimp only
  rw [r1,e]
  exact ⟨rfl,m,recoverBoth m⟩
end Choice59
#print axioms Choice59.equivalent
#print axioms Choice59.price
#print axioms Choice59.recovered

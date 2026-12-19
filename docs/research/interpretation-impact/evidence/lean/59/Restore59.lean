import Share59
import Plan59
import Sparse59
namespace Restore59
open Surface59 Mask59 Share59 Anchor59 Sparse59
def chars (t : Txt) (m : Mask) (i : Nat) := (pickFrom i t m).map Prod.snd
theorem takePart (a r : Txt) (m : Mask) (i : Nat) :
    chars (a++r) (List.replicate a.length true ++ m) i =
      a ++ chars r m (i+a.length) := by
  induction a generalizing i with
  | nil => simp
  | cons h t ih =>
    simp only [List.length_cons,List.replicate_succ,List.cons_append]
    change h :: chars (t++r) (List.replicate t.length true ++ m) (i+1) = _
    rw [ih]
    simp [Nat.add_comm,Nat.add_left_comm]

theorem skipPart (a r : Txt) (m : Mask) (i : Nat) :
    chars (a++r) (List.replicate a.length false ++ m) i =
      chars r m (i+a.length) := by
  induction a generalizing i with
  | nil => simp
  | cons h t ih =>
    simp only [List.length_cons,List.replicate_succ,List.cons_append]
    change chars (t++r) (List.replicate t.length false ++ m) (i+1) = _
    rw [ih]
    simp [Nat.add_comm,Nat.add_left_comm]

theorem restore (a gap b : Txt) :
    chars (a ++ (gap ++ b)) (select a gap b) 0 = a ++ b := by
  have full (j : Nat) : chars b (List.replicate b.length true) j = b := by
    have := takePart b [] [] j
    simpa [chars,pickFrom] using this
  rw [select,takePart,skipPart,full]

theorem recoverBoth {signs : List Txt} {t : Txt} {f : Frame} (ok : f ∈ frames signs t) :
    chars t (left f) 0 = f.pre ++ f.x ++ f.tailPart ∧
    chars t (right f) 0 = f.pre ++ (f.y ++ f.tailPart) := by
  have h := ((frameIff _ _ _).mp ok).2.2.2.2
  rw [h]
  exact ⟨by simpa only [List.append_assoc,raw,left] using restore (f.pre++f.x) (f.sign++f.y) f.tailPart,
    by simpa only [List.append_assoc,raw,right] using restore f.pre (f.x++f.sign) (f.y++f.tailPart)⟩

theorem spellIff (t : Txt) (m : Mask) (n : Nat) (len : m.length = t.length) :
    spell t [()] n ((),pickFrom 0 t m) ↔ blocks m ≤ n := by
  constructor
  · rintro ⟨_,u,l,h,e⟩
    exact (pickFrom_injective t 0 u m l len e) ▸ h
  · exact fun h => ⟨List.mem_cons_self,m,len,h,rfl⟩

theorem exactPrice {signs : List Txt} {t : Txt} {f : Frame} (ok : f ∈ frames signs t)
    (n : Nat) :
    (spell t [()] n ((),pickFrom 0 t (left f)) ∧ spell t [()] n ((),pickFrom 0 t (right f))) ↔
      max (1+weight f.tailPart) (weight f.pre+1) ≤ n := by
  obtain ⟨l,r,a,b⟩ := sharp ok
  rw [spellIff _ _ _ l,spellIff _ _ _ r,a,b,Nat.max_le]
end Restore59
#print axioms Restore59.takePart
#print axioms Restore59.skipPart
#print axioms Restore59.restore
#print axioms Restore59.recoverBoth
#print axioms Restore59.spellIff
#print axioms Restore59.exactPrice

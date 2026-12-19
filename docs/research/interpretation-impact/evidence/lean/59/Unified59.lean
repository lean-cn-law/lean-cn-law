import Path59
import Twin59
namespace Unified59
open Surface59 Share59 Address59 Search59 Choice59 Path59 Twin59 Anchor59 Log59
def certificate (ss : List Txt) (t : Txt) (f : Frame) :=
  f ∈ frames ss t ∧
  Restore59.chars t (left f) 0 = f.pre ++ f.x ++ f.tailPart ∧
  Restore59.chars t (right f) 0 = f.pre ++ (f.y ++ f.tailPart) ∧
  test t f = .passed (charge f) ∧
  ∀ k, Safe t tags (meter t f) pairs either k ↔ charge f ≤ k

theorem endToEnd {l s r : Txt} {ss : List Txt} (ok : s ∈ ss) (n : s ≠ [])
    (hl : l ≠ []) (hr : r ≠ []) :
    let a := l.length
    let b := r.length
    let d := lg a + lg b
    let p := optimal a b
    let t := l ++ (s ++ r)
    (rectangle l s r).length = a*b ∧
    (∀ f, atCut l s r f →
      let u := key f
      let v := Axis59.run p u.1 u.2
      let restored := frame l s r v.1 v.2
      actual p u.1 u.2 ≤ d ∧ restored = f ∧ certificate ss t restored) ∧
    (∀ q, Resolves q l s r →
        ∃ f, atCut l s r f ∧ d ≤ actual q (key f).1 (key f).2) := by
  obtain ⟨upper,lower⟩ :=
    reachable _ _ (List.length_pos_iff.mpr hl) (List.length_pos_iff.mpr hr)
  refine ⟨size l s r,?_,?_⟩
  · intro f m
    obtain ⟨e,recov,_,_⟩ := recovered ok n m
    dsimp only
    rw [e] at recov ⊢
    obtain ⟨u,v⟩ := Restore59.recoverBoth recov
    exact ⟨upper _ _,rfl,recov,u,v,operational recov,Twin59.sharp recov⟩
  · intro q good
    obtain ⟨i,j,x,y,h⟩ := lower q ((equivalent _ _ _ _).mp good)
    obtain ⟨c,e⟩ := coordinates l s r i j x y
    exact ⟨_,c,by rw [e]; exact h⟩
end Unified59
#print axioms Unified59.endToEnd

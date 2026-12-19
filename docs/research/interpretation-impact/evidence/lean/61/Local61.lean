import Master61
namespace Local61
open Chain61 Basis61 Master61 Fields61 Compile61 Derive61
variable {W O K Y G A I : Type} {D : W → Prop} {obs : W → O}
    {f : K → W → Bool} {S : Pairs W}

/-- Strengthening after review. Localize the disagreeing edge to the original cell.
The two endpoints may change. -/
theorem inside (cut : robust D obs f S) (s : K → Prop) (a : W → Y)
    {x y : W} (e : fiber D (record obs f s) x y) (d : a x ≠ a y) :
    ∃ u v, tested D (record obs f s) S u v ∧
      record obs f s u = record obs f s x ∧ record obs f s v = record obs f s x ∧
      a u ≠ a v := by
  classical
  let c := record obs f s
  let aa := fun w => if c w = c x then a w else a x
  have yx : c y = c x := e.2.2.symm
  have dif : aa x ≠ aa y := by simpa only [aa,ite_eq_left rfl,ite_eq_left yx] using d
  obtain ⟨u,v,t,n⟩ := exposed cut s aa e dif
  have uv : c u = c v := t.1.2.2
  by_cases h : c v = c x
  · have ux := uv.trans h
    exact ⟨u,v,t,ux,h,by simpa only [aa,ite_eq_left ux,ite_eq_left h] using n⟩
  · have ux : c u ≠ c x := fun z => h (uv.symm.trans z)
    exact False.elim (n (by simp only [aa,ite_eq_right ux,ite_eq_right h]))

/-- Use a single Boolean output to orient a discrepancy. Every passing explanation
of the witness in that cell touches an omitted atom of the generated schema. -/
theorem locate [DecidableEq G] {src : List (Block I)} {lex : Lex I A G} {v : W → A → Bool}
    (cut : robust D obs f S) (s : K → Prop) (keep : A → Prop)
    (visible : ∀ i j, fiber D (record obs f s) i j → ∀ a, keep a → v i a = v j a)
    (g : G) {x y : W} (e : fiber D (record obs f s) x y)
    (yes : engine src lex (v x) g = true) (no : engine src lex (v y) g = false) :
    ∃ u w, fiber D (record obs f s) u w ∧ (S u w ∨ S w u) ∧
      record obs f s u = record obs f s x ∧
      engine src lex (v u) g = true ∧ engine src lex (v w) g = false ∧
      (∃ t : Tree (legal src lex) g, Fits (v u) t) ∧
      ∀ t : Tree (legal src lex) g, Fits (v u) t →
        ∃ l p, Path l t p ∧ l.1 ∈ generate src lex ∧ ¬keep l.1 ∧ v u l.1 = l.2 ∧ v w l.1 ≠ l.2 := by
  let a := fun z => engine src lex (v z) g
  have dif : a x ≠ a y := by simp [a,yes,no]
  obtain ⟨u,w,⟨t,m⟩,ux,wx,n⟩ := inside cut s a e dif
  have rev : fiber D (record obs f s) w u := ⟨t.2.1,t.1,t.2.2.symm⟩
  cases hu : a u <;> cases hw : a w
  · exact False.elim (n (hu.trans hw.symm))
  · exact ⟨w,u,rev,.inr m,wx,hw,hu,diagnosis src lex keep (visible w u rev) g hw hu⟩
  · exact ⟨u,w,t,.inl m,ux,hu,hw,diagnosis src lex keep (visible u w t) g hu hw⟩
  · exact False.elim (n (hu.trans hw.symm))
end Local61

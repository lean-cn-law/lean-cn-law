namespace Bounds26
open Cover26 Search26
variable {K X : Type}
def lower (a : X → Prop) (b : K → X → Prop) (auth : (K → Prop) → Prop)
    (pool : List K) (panel : List X) (s : K → Prop) :=
  sub s (sel pool) ∧ auth s ∧ representative a b pool panel ∧ sample a b s panel
def upper (a : X → Prop) (b : K → X → Prop) (auth : (K → Prop) → Prop)
    (pool : List K) (panel : List X) (s : K → Prop) :=
  sub s (sel pool) ∧ auth s ∧ ∀ x ∈ panel, a x ↔ unionOf b s x

theorem low (a : X → Prop) (b : K → X → Prop) (lo auth : (K → Prop) → Prop)
    (pool : List K) (panel : List X) (s : K → Prop)
    (h : sub lo auth) (v : lower a b lo pool panel s) : link a b auth s :=
  (liftPanel a b auth pool panel v.2.2.1 s v.1).mpr ⟨h s v.2.1,v.2.2.2⟩

theorem high (a : X → Prop) (b : K → X → Prop) (auth hi : (K → Prop) → Prop)
    (pool : List K) (panel : List X) (s : K → Prop)
    (h : sub auth hi) (completePool : ∀ t, auth t → sub t (sel pool))
    (v : link a b auth s) : upper a b hi pool panel s :=
  ⟨completePool s v.2.1,h s v.2.1,fun x _ => v.2.2.1 x⟩

theorem tightens (a : X → Prop) (b : K → X → Prop) (h g : (K → Prop) → Prop)
    (pool : List K) (p q : List X) (extra : sub (sel p) (sel q)) (refineAuth : sub g h) :
    sub (upper a b g pool q) (upper a b h pool p) :=
  fun s v => ⟨v.1,refineAuth s v.2.1,fun x i => v.2.2 x (extra x i)⟩

theorem eliminate (a : X → Prop) (b : K → X → Prop) (h : (K → Prop) → Prop)
    (pool : List K) (p : List X) (s : K → Prop) (x : X)
    (bad : ¬ (a x ↔ unionOf b s x)) : ¬ upper a b h pool (x::p) s :=
  fun v => bad (v.2.2 x (by simp))

theorem closeGap (lo trueSet hi : (K → Prop) → Prop) (l : sub lo trueSet)
    (u : sub trueSet hi) (eq : sub hi lo) : lo = trueSet ∧ trueSet = hi := by
  constructor
  · funext s; exact propext ⟨l s,fun h => eq s (u s h)⟩
  · funext s; exact propext ⟨u s,fun h => l s (eq s h)⟩

-- Either find a new distinguishing record or prove that the two relations already agree.
theorem cut (a : X → Prop) (b : K → X → Prop) (h : (K → Prop) → Prop)
    (pool : List K) (p : List X) (s : K → Prop)
    (seen : upper a b h pool p s) (ne : ¬ exactOn a b s) :
    ∃ x, x ∉ p ∧ ¬ upper a b h pool (x::p) s := by
  obtain ⟨x,n⟩ := Classical.not_forall.mp ne
  exact ⟨x,fun i => n (seen.2.2 x i),eliminate a b h pool p s x n⟩

-- Separate failure of coverage from lack of input diversity.
theorem panelTrap :
    sample (fun _ : Bool => True) (fun _ : Unit => fun x => x = true) (fun _ => True) [true] ∧
    ¬ exactOn (fun _ : Bool => True) (fun _ : Unit => fun x => x = true) (fun _ => True) := by
  constructor
  · exact ⟨⟨true,by simp,trivial⟩,by simp [unionOf],
      fun i _ => ⟨true,by simp,trivial,rfl,fun _ _ _ => Subsingleton.elim _ _⟩⟩
  · intro e
    obtain ⟨_,_,r⟩ := (e false).mp trivial
    exact Bool.false_ne_true r

theorem privateTrap :
    link (fun _ : Bool => True) (fun i x => x = i) (fun _ => True) (fun _ => True) ∧
    ¬ sample (fun _ : Bool => True) (fun i x => x = i) (fun _ => True) [true] := by
  constructor
  · rw [evidence]
    exact ⟨⟨true,trivial⟩,trivial,fun x _ => ⟨x,trivial,rfl⟩,fun _ _ _ _ => trivial,
      fun i _ => ⟨i,trivial,rfl,fun _ _ h => h.symm⟩⟩
  · rintro ⟨_,_,p⟩
    obtain ⟨x,i,_,e,_⟩ := p false trivial
    simp [e] at i
end Bounds26

#print axioms Bounds26.low
#print axioms Bounds26.high
#print axioms Bounds26.tightens
#print axioms Bounds26.eliminate
#print axioms Bounds26.closeGap
#print axioms Bounds26.cut
#print axioms Bounds26.panelTrap
#print axioms Bounds26.privateTrap

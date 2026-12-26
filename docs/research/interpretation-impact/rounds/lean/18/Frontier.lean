namespace Frontier18
open Synthesis18
variable {F W : Type}
def agrees (v : W → F → Bool) (t : W → Bool) (xs : List W) (e : Expr F) :=
  ∀ x ∈ xs, eval v x e = t x
def floorAt (v : W → F → Bool) (t : W → Bool) (xs : List W) (y : W) :=
  ∃ x ∈ xs, t x = true ∧ below v x y
def ceilingAt (v : W → F → Bool) (t : W → Bool) (xs : List W) (y : W) :=
  ∀ x ∈ xs, below v y x → t x = true
theorem leastFit (v : W → F → Bool) (fs : List F) (allF : ∀ a, a ∈ fs)
    (t : W → Bool) (xs : List W) (h : grows v (fun x => x ∈ xs) t) :
    agrees v t xs (synth v fs t xs) := by
  intro y yy
  have eq : eval v y (synth v fs t xs) = true ↔ t y = true := by
    rw [synthIff v fs allF]
    exact ⟨fun ⟨x,xx,p,r⟩ => h x y xx yy r p,
        fun p => ⟨y,yy,p,fun _ e => e⟩⟩
  cases z : eval v y (synth v fs t xs) <;> cases u : t y <;> simp_all
theorem must (v : W → F → Bool) (fs : List F) (allF : ∀ a, a ∈ fs)
    (t : W → Bool) (xs : List W) (h : grows v (fun x => x ∈ xs) t) (y : W) :
    floorAt v t xs y ↔ ∀ e, agrees v t xs e → eval v y e = true := by
  constructor
  · rintro ⟨x,m,p,q⟩ e fit
    exact preserve v x y q e ((fit x m).trans p)
  · intro good
    exact (synthIff v fs allF t xs y).mp (good _ (leastFit v fs allF t xs h))
theorem may (v : W → F → Bool) (fs : List F) (allF : ∀ a, a ∈ fs)
    (t : W → Bool) (xs : List W) (h : grows v (fun x => x ∈ xs) t) (y : W) :
    ceilingAt v t xs y ↔ ∃ e, agrees v t xs e ∧ eval v y e = true := by
  constructor
  · intro high
    refine ⟨.either (synth v fs t xs) (clause v y fs),?_,?_⟩
    · intro x xx
      simp only [eval,leastFit v fs allF t xs h x xx]
      cases a : eval v x (clause v y fs)
      · simp
      · have d : below v y x := fun f => (clauseIff _ _ _ _).mp a f (allF f)
        simp [high x xx d]
    · have yes := (clauseIff v y y fs).mpr (fun _ _ q => q)
      simp [eval,yes]
  · rintro ⟨e,good,k⟩ x xx d
    exact (good x xx).symm.trans (preserve v y x d e k)
theorem two (v : W → F → Bool) (fs : List F) (allF : ∀ a, a ∈ fs)
    (t : W → Bool) (xs : List W) (h : grows v (fun x => x ∈ xs) t) (y : W)
    (lo : ¬floorAt v t xs y) (hi : ceilingAt v t xs y) :
    ∃ e f, agrees v t xs e ∧ agrees v t xs f ∧ eval v y e ≠ eval v y f := by
  obtain ⟨f,g,a⟩ := (may v fs allF t xs h y).mp hi
  exact ⟨_,f,leastFit v fs allF t xs h,g,fun q => lo ((synthIff v fs allF t xs y).mp (q.trans a))⟩
end Frontier18

#print axioms Frontier18.leastFit
#print axioms Frontier18.must
#print axioms Frontier18.may
#print axioms Frontier18.two

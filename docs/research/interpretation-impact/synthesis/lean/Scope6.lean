import Frontier6
/- Exact price of closing a file for one question, not every possible
   downstream problem. Complete local node checks are shared across uses. -/
namespace S6.Trail
open File
variable {N J W E : Type} (a : Trail N E J) (closed : N → Prop)
  (s : E → Prop) (k : Nat) (d : W → Prop) (r : E → W → Prop)

def observe := (outside a.lost k).observe d r
def protectedBy (e : E) := s e ∧ ∀ n, a.At e n → closed n
def Assured (p : W → Prop) :=
  ∀ t, a.Completion closed t → (t.observe k d r).Release s p

theorem enlarge {t : Trail N E J} (v : ∀ j e, s e → a.lost j e → t.lost j e)
    (w : W) (h : (a.observe k d r).May s w) : (t.observe k d r).May s w := by
  obtain ⟨f,u,m,x⟩ := h
  refine ⟨f,u,m,?_⟩
  intro e l available
  apply x e l
  rintro ⟨i,j,q,y⟩
  exact available ⟨i,j,q,v j e l y⟩

-- The two extremes can be different completions. A nonempty union
-- alone is not sufficient when the lower completion has no witness.
theorem ends (p : W → Prop) :
    a.Assured closed s k d r p ↔
    (a.observe k d r).Live s ∧ ((a.fill closed).observe k d r).Entails s p := by
  constructor
  · intro yes
    exact ⟨(yes _ (a.actual closed)).1,(yes _ (a.greatest closed)).2⟩
  · rintro ⟨⟨w,u⟩,v⟩ t sys
    refine ⟨⟨w,a.enlarge s k d r (fun _ _ _ => a.low closed sys) w u⟩,?_⟩
    intro x m
    apply v
    exact t.enlarge s k d r
      (fun j e _ h => (a.sharp closed j e).mpr (a.upper closed sys h)) x m

theorem secure (j₀ : J) (hk : 0 < k) (w : W) :
    ((a.fill closed).observe k d r).May s w ↔
    (a.observe k d r).May (a.protectedBy closed s) w := by
  constructor
  · rintro ⟨f,u,m,q⟩
    refine ⟨f,u,m,?_⟩
    rintro e ⟨l,c⟩ active
    apply q e l
    rintro ⟨i,j,v,h⟩
    rcases (a.sharp closed j e).mp h with old|⟨n,t,no⟩
    · exact active ⟨i,j,v,old⟩
    · exact no (c n t)
  · rintro ⟨f,u,_,q⟩
    let g : Fin k → Option J := fun i => some ((f i).getD j₀)
    refine ⟨g,u,trivial,?_⟩
    intro e l active
    have c : ∀ n, a.At e n → closed n := by
      intro n t
      apply Classical.byContradiction
      intro no
      let i : Fin k := ⟨0,hk⟩
      exact active ⟨i,_,rfl,(a.sharp closed _ e).mpr (.inr ⟨n,t,no⟩)⟩
    apply q e ⟨l,c⟩
    rintro ⟨i,j,v,h⟩
    have m : g i = some j := by simp [g,v]
    exact active ⟨i,j,m,(a.sharp closed j e).mpr (.inl h)⟩

variable (p : W → Prop)
theorem answer (j₀ : J) (hk : 0 < k) :
    a.Assured closed s k d r p ↔ (a.observe k d r).Live s ∧
      (a.observe k d r).Entails (a.protectedBy closed s) p := by
  rw [a.ends]
  unfold S5Trust.Model.Entails
  simp only [a.secure closed s k d r j₀ hk]

def support (q : E → Prop) :=
   (∀ e, q e → s e) ∧ (a.observe k d r).Entails q p

theorem justify (j₀ : J) (hk : 0 < k) :
    a.Assured closed s k d r p ↔ (a.observe k d r).Live s ∧
      ∃ q, a.support s k d r p q ∧ ∀ n, a.required q n → closed n := by
  rw [a.answer closed s k d r p j₀ hk]
  constructor
  · rintro ⟨v,h⟩
    refine ⟨v,a.protectedBy closed s,⟨fun _ l => l.1,h⟩,?_⟩
    rintro n ⟨_,l,t⟩
    exact l.2 _ t
  · rintro ⟨v,q,⟨m,y⟩,h⟩
    refine ⟨v,?_⟩
    rintro w ⟨f,x,z,u⟩
    exact y w ⟨f,x,z,fun e b => u e ⟨m e b,fun n t => h n ⟨e,b,t⟩⟩⟩

-- For a fixed scope with a witness, the achievable price frontier
-- equals that of the unions of reachable nodes of sufficient selections.
theorem price (j₀ : J) (hk : 0 < k) (fee : (N → Prop) → Nat)
    (mon : ∀ x y, (∀ n, x n → y n) → fee x ≤ fee y) (n : Nat) :
    (∃ c, a.Assured c s k d r p ∧ fee c ≤ n) ↔
    (a.observe k d r).Live s ∧ ∃ q, a.support s k d r p q ∧ fee (a.required q) ≤ n := by
  constructor
  · rintro ⟨c,h,v⟩
    obtain ⟨live,q,sup,f⟩ := (a.justify c s k d r p j₀ hk).mp h
    exact ⟨live,q,sup,Nat.le_trans (mon _ _ f) v⟩
  · rintro ⟨live,q,sup,v⟩
    exact ⟨a.required q,(a.justify _ s k d r p j₀ hk).mpr ⟨live,q,sup,fun _ u => u⟩,v⟩

theorem omitted (j₀ : J) (hk : 0 < k) (life : (a.observe k d r).Live s)
    (no : ¬ a.Assured closed s k d r p) :
    ∃ w, ((a.fill closed).observe k d r).May s w ∧ ¬ p w ∧
      (a.observe k d r).May (a.protectedBy closed s) w := by
  apply Classical.byContradiction
  intro h
  apply no
  apply (a.ends closed s k d r p).mpr
  exact ⟨life,fun w u => Classical.byContradiction fun v =>
    h ⟨w,u,v,(a.secure closed s k d r j₀ hk w).mp u⟩⟩
end S6.Trail

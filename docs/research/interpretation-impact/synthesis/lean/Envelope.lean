import Trust
/- Which evidence-dependency abstractions are safe for every input?
   Compare masks by the WHOLE set of still binding assertions. One
   universal two-world test is needed per possible external mask. -/
namespace S5Envelope
open S5Trust
structure Profile (E H : Type) where
  legal : H → Prop
  intact : H → E → Prop

namespace Profile
variable {E H K W : Type} (src : Profile E H) (sim : Profile E K) (s : E → Prop)
def observe (scope : W → Prop) (reported : E → W → Prop) : Model W E H :=
  ⟨scope, src.legal, src.intact, reported⟩
def Shadow :=
  ∀ h, src.legal h → ∃ k, sim.legal k ∧ ∀ e, s e → sim.intact k e → src.intact h e

theorem sufficient (d : src.Shadow sim s) (scope : W → Prop)
    (reported : E → W → Prop) (x : W) :
    (src.observe scope reported).May s x → (sim.observe scope reported).May s x :=
  Model.enlarge (src.observe scope reported) s (sim.observe scope reported) (fun _ q => q) d (fun _ _ _ q => q) x

-- A reference world survives every legal mask; a challenger world
-- satisfies exactly the evidence left intact in the source profile.
def probe (h : H) (e : E) (x : Bool) := x = false ∨ src.intact h e
def law (h : H) := src.observe (fun _ => True) (src.probe h)
def run (h : H) := sim.observe (fun _ => True) (src.probe h)
def Predicts := ∀ v : E → Bool → Prop,
  (sim.observe (fun _ => True) v).Release s (fun b => b = false) →
    (src.observe (fun _ => True) v).Entails s (fun b => b = false)

theorem tight (l : ∃ k, sim.legal k) : src.Shadow sim s ↔ src.Predicts sim s := by
  constructor
  · intro h v c x i
    exact c.2 x (src.sufficient _ _ h _ _ x i)
  · intro p h a
    have present : (src.law h).May s true :=
      ⟨h,trivial,a,fun _ _ b => Or.inr b⟩
    have d : (src.run sim h).May s true := by
      apply Classical.byContradiction
      intro k
      obtain ⟨b,t⟩ := l
      have cert : (src.run sim h).Release s (fun x => x = false) := by
        refine ⟨⟨false,b,trivial,t,fun _ _ _ => Or.inl rfl⟩,?_⟩
        intro x i
        cases x with
        | false => rfl
        | true => exact (k i).elim
      exact Bool.noConfusion (p (src.probe h) cert true present)
    obtain ⟨k,_,v,g⟩ := d
    exact ⟨k,v,fun e m i => (g e m i).resolve_left (by decide)⟩

-- Comparing projections claim by claim loses the shared failure pattern.
def oneByOne := ∀ h, src.legal h → ∀ e, s e →
  ∃ k, sim.legal k ∧ (sim.intact k e → src.intact h e)
theorem marginal (p : src.Shadow sim s) : src.oneByOne sim s := by
  intro h i e m
  obtain ⟨k,j,g⟩ := p h i
  exact ⟨k,j,g e m⟩

theorem commute {H' : Type} (t : Profile E H') (p : src.Shadow sim s)
    (q : sim.Shadow t s) : src.Shadow t s := by
  intro h i
  obtain ⟨k,j,g⟩ := p h i
  obtain ⟨u,v,f⟩ := q k j
  exact ⟨u,v,fun e m a => g e m (f e m a)⟩

-- Same two apparent sources, one external root. Each individual failure
-- can be simulated. The single outage which disables both cannot.
def hub : Profile Bool Bool := ⟨fun _ => True,fun h _ => h = false⟩
def split : Profile Bool (Option Bool) :=
  ⟨fun _ => True,fun h e => h ≠ some e⟩
theorem falseSplit :
    hub.oneByOne split (fun _ => True) ∧ ¬hub.Shadow split (fun _ => True) ∧
    ¬hub.Predicts split (fun _ => True) := by
  have n : ¬hub.Shadow split (fun _ => True) := by
    intro p
    obtain ⟨k,_,d⟩ := p true trivial
    have x := d false trivial
    have y := d true trivial
    cases k with
    | none => exact Bool.noConfusion (x (by simp [split]))
    | some b =>
      cases b
      · exact Bool.noConfusion (y (by simp [split]))
      · exact Bool.noConfusion (x (by simp [split]))
  refine ⟨?_,n,fun f => n ((tight _ _ _ ⟨none,trivial⟩).mpr f)⟩
  exact fun _ _ e _ => ⟨some e,trivial,fun v => (v rfl).elim⟩

end Profile
end S5Envelope

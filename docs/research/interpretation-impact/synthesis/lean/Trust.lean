import Menu

/- Distribution-free model. A channel can be a whole file, a conclusion
   derived by a licensed rule, or a separately authenticated observation.
   No probabilities, no negative consequences of silence, no presumed
   independence. There is one fault environment for the entire world. -/
namespace S5Trust

structure Model (W E H : Type) where
  scope : W → Prop
  fault : H → Prop
  intact : H → E → Prop
  allow : E → W → Prop

namespace Model
variable {W E H : Type} (m : Model W E H) (s : E → Prop)
def Joint (x : W) (h : H) :=
  m.scope x ∧ m.fault h ∧ ∀ e, s e → m.intact h e → m.allow e x
def May (x : W) := ∃ h, m.Joint s x h
def Live := ∃ x, m.May s x
def Entails (p : W → Prop) := ∀ x, m.May s x → p x
def Release (p : W → Prop) := m.Live s ∧ m.Entails s p
def Active (a : W → Prop) := ∃ x, m.May s x ∧ a x
def Cover (bad : W → Prop) :=
  ∀ x, m.scope x → bad x → ∀ h, m.fault h →
    ∃ e, s e ∧ m.intact h e ∧ ¬m.allow e x

-- Cover is a proof obligation for every counterexample and every
-- admissible failure pattern, not a vote of apparently distinct files.
theorem cut (bad : W → Prop) :
    m.Cover s bad ↔ ∀ x, bad x → ¬m.May s x := by
  constructor
  · intro a x b q
    obtain ⟨h,dx,fh,u⟩ := q
    obtain ⟨e,es,f,v⟩ := a x dx b h fh
    exact v (u e es f)
  · intro a x dx b h fh
    apply Classical.byContradiction
    intro no
    apply a x b
    refine ⟨h,dx,fh,?_⟩
    intro e es f
    exact Classical.byContradiction fun v => no ⟨e,es,f,v⟩

theorem certificate (p : W → Prop) :
    m.Release s p ↔ m.Live s ∧ m.Cover s (fun w => ¬p w) := by
  rw [cut]
  exact ⟨fun a => ⟨a.1,fun x b h => b (a.2 x h)⟩,
    fun a => ⟨a.1,fun x h => Classical.byContradiction fun b => a.2 x b h⟩⟩

-- Certifying the implication does not show its antecedent is realizable.
theorem implication (a b : W → Prop) :
    (m.Active s a ∧ m.Release s (fun x => a x → b x)) ↔
      m.Active s a ∧ m.Cover s (fun x => a x ∧ ¬ b x) := by
  rw [cut]
  constructor
  · rintro ⟨u,_,e⟩
    exact ⟨u,fun x z h => z.2 (e x h z.1)⟩
  · rintro ⟨u,e⟩
    obtain ⟨w,h,ha⟩ := u
    exact ⟨⟨w,h,ha⟩,⟨w,h⟩,fun x i f => Classical.byContradiction fun z => e x ⟨f,z⟩ i⟩

-- External adequacy is directional. All genuine situations must have
-- a jointly honest realization. This gives containment, not equality.
def Adequate (real : W → Prop) := ∀ x, real x → m.May s x
theorem sound (real p : W → Prop) (ok : m.Adequate s real)
    (cert : m.Release s p) : ∀ x, real x → p x :=
  fun x r => cert.2 x (ok x r)
theorem weakest (real : W → Prop) (l : m.Live s) :
    m.Adequate s real ↔ ∀ p : W → Prop, m.Release s p → ∀ x, real x → p x :=
  ⟨fun a _ c => sound _ _ _ _ a c,fun d => d _ ⟨l,fun _ h => h⟩⟩

-- Exact under all realizations consistent with this model. Singleton
-- realizations prove necessity. No assumption that the realized case
-- coincides with the largest compatible set.
theorem allRealizations (p : W → Prop) :
    m.Entails s p ↔
      ∀ real : W → Prop, (∃ x, real x) → m.Adequate s real → ∀ x, real x → p x := by
  constructor
  · exact fun a _ _ ok x r => a x (ok x r)
  · intro a x i
    exact a (fun y => y = x) ⟨x,rfl⟩ (by rintro _ rfl; exact i) x rfl

theorem opposed (p : W → Prop) (u : m.Active s p) (v : m.Active s (fun x => ¬p x)) :
    ¬ ∃ verdict : Prop, ∀ x, m.May s x → (verdict ↔ p x) := by
  obtain ⟨a,ma,pa⟩ := u
  obtain ⟨b,mb,pb⟩ := v
  rintro ⟨verdict,h⟩
  exact pb ((h b mb).mp ((h a ma).mpr pa))

theorem restrict {t : E → Prop} (sub : ∀ e, s e → t e) {x : W} :
    m.May t x → m.May s x := by
  rintro ⟨h,dx,f,v⟩
  exact ⟨h,dx,f,fun e a => v e (sub e a)⟩

-- Use all admitted evidence to check consistency. Never certify a
-- conclusion by ignoring an already-admitted conflicting document.
theorem noPicking (t : E → Prop) (p : W → Prop) :
    m.Release t p ↔ m.Live t ∧
      ∃ u : E → Prop, (∀ e, u e → t e) ∧ m.Cover u (fun x => ¬p x) := by
  rw [certificate]
  constructor
  · exact fun a => ⟨a.1,t, fun _ e => e,a.2⟩
  · rintro ⟨l,u,i,e⟩
    exact ⟨l,fun x dx b h f => by
      obtain ⟨v,q,k,n⟩ := e x dx b h f
      exact ⟨v,i v q,k,n⟩⟩

theorem exactCover (t : E → Prop) (sub : ∀ e, s e → t e) :
    (∀ x, m.May s x ↔ m.May t x) ↔ m.Cover s (fun x => ¬m.May t x) := by
  rw [cut]
  exact ⟨fun a x h u => h ((a x).mp u),
    fun a x => ⟨fun u => Classical.byContradiction fun h => a x h u,
      restrict _ _ sub⟩⟩

-- If guarantees about the fault process weaken, every previous
-- feasible world is still feasible. A previously selected refusal can
-- be reused only after checking the new possibilities.
theorem enlarge {K : Type} (n : Model W E K)
    (domain : ∀ x, m.scope x → n.scope x)
    (weaker : ∀ h, m.fault h → ∃ k, n.fault k ∧
      ∀ e, s e → n.intact k e → m.intact h e)
    (loose : ∀ e, s e → ∀ x, m.allow e x → n.allow e x) (x : W) :
    m.May s x → n.May s x := by
  rintro ⟨h,a,f,r⟩
  obtain ⟨k,g,v⟩ := weaker h f
  exact ⟨k,domain x a,g,fun e q i => loose e q x (r e q (v e q i))⟩

theorem omission {K : Type} (n : Model W E K) (l : m.Live s) :
    (∀ p : W → Prop, m.Release s p → n.Entails s p) ↔
      ∀ x, n.May s x → m.May s x :=
  ⟨fun a => a (m.May s) ⟨l,fun _ h => h⟩, fun a _ c x i => c.2 x (a x i)⟩

end Model
end S5Trust

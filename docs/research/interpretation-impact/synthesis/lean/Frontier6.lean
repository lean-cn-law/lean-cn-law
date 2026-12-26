import Parentage
/- A closed node certifies BOTH its outgoing parent list and its own
   origin list. At any other node extra parents and origins are allowed.
   Index types include latent nodes and causes. No acyclicity required. -/
namespace S6.Trail
open File
variable {N E J I : Type} (a : Trail N E J) (closed : N → Prop)
def Completion (t : Trail N E J) :=
  t.start = a.start ∧ (∀ n m, a.parent n m → t.parent n m) ∧
  (∀ n j, a.origin n j → t.origin n j) ∧
  (∀ n, closed n → ∀ m, t.parent n m → a.parent n m) ∧
  (∀ n, closed n → ∀ j, t.origin n j → a.origin n j)

def gap (e : E) := ∃ n, a.At e n ∧ ¬closed n
def high (j : J) (e : E) := a.lost j e ∨ a.gap closed e
def fill : Trail N E J :=
  ⟨a.start,a.parent,fun n j => a.origin n j ∨ ¬closed n⟩
theorem actual : a.Completion closed a :=
  ⟨rfl,fun _ _ h => h,fun _ _ h => h,fun _ _ _ h => h,fun _ _ _ h => h⟩
theorem greatest : a.Completion closed (a.fill closed) :=
  ⟨rfl,fun _ _ h => h,fun _ _ h => .inl h,fun _ _ _ h => h,
    fun _ c _ h => h.resolve_right (· c)⟩

theorem extendsPath {t : Trail N E J} (v : a.Completion closed t) {e n} (p : a.At e n) :
    t.At e n := by
  induction p with
  | start => rw [← v.1]; exact .start
  | up _ h s => exact .up s (v.2.1 _ _ h)

theorem low {t : Trail N E J} (v : a.Completion closed t) {e j} (q : a.lost j e) :
    t.lost j e := by
  obtain ⟨n,h,o⟩ := q
  exact ⟨n,a.extendsPath closed v h,v.2.2.1 n j o⟩

theorem escape {t : Trail N E J} (v : a.Completion closed t) {e n} (p : t.At e n) :
    a.At e n ∨ a.gap closed e := by
  induction p with
  | start => rw [v.1]; exact .inl .start
  | @up n m _ h s =>
    rcases s with u|u
    · by_cases c : closed n
      · exact .inl (.up u (v.2.2.2.1 _ c _ h))
      · exact .inr ⟨_,u,c⟩
    · exact .inr u

theorem upper {t : Trail N E J} (v : a.Completion closed t) {e j} (q : t.lost j e) :
    a.high closed j e := by
  obtain ⟨n,h,o⟩ := q
  rcases a.escape closed v h with u|u
  · by_cases c : closed n
    · exact .inl ⟨_,u,v.2.2.2.2 n c j o⟩
    · exact .inr ⟨_,u,c⟩
  · exact .inr u

-- One and the same completion realizes the upper bound simultaneously
-- for all causes and all claims. This is stronger than pointwise possibility.
theorem sharp (j : J) (e : E) : (a.fill closed).lost j e ↔ a.high closed j e := by
  refine ⟨a.upper closed (a.greatest closed),?_⟩
  rintro (v|⟨n,h,no⟩)
  · exact a.low closed (a.greatest closed) v
  · exact ⟨n,a.extendsPath closed (a.greatest closed) h, .inr no⟩

variable (b : File I) (dep : E → I → Prop) (s : E → Prop)
def Robust := ∀ t, a.Completion closed t → t.Warrant b dep s

theorem complete : a.Robust closed b dep s ↔ b.Each dep s (a.high closed) := by
  constructor
  · intro y
    have q := ((a.fill closed).parents b dep s).mp (y _ (a.greatest closed))
    exact transfer b dep s (fun j e _ => (a.sharp closed j e).mpr) q
  · intro h t v
    exact (t.parents b dep s).mpr (transfer b dep s (fun _ _ _ => a.upper closed v) h)

theorem allPredictions (ok : b.OK) :
    (∀ t, a.Completion closed t → ∀ k, (outside t.lost k).Predicts (b.reduced k dep) s) ↔
      b.Each dep s (a.high closed) := by
  rw [← a.complete closed b dep s]
  exact ⟨fun h t w => (t.audit b dep s ok).mpr (h t w),
    fun h t w => (t.audit b dep s ok).mp (h t w)⟩

-- Conditional necessity is for ALL possible report assignments. It
-- does not diagnose a particular decision from the existence of a gap.
theorem blocked (ok : b.OK) (no : ¬ a.Robust closed b dep s) :
    ∃ t, a.Completion closed t ∧ ∃ reports : E → Bool → Prop,
      ((b.reduced 1 dep).observe (fun _ => True) reports).Release s (· = false) ∧
      ((outside t.lost 1).observe (fun _ => True) reports).May s true := by
  have v := a.greatest closed
  refine ⟨_,v,b.refutation dep s _ ok ?_⟩
  intro valid
  apply no
  exact (a.complete closed b dep s).mpr
    (transfer b dep s (fun j e _ => (a.sharp closed j e).mpr) valid)

def required (n : N) := ∃ e, s e ∧ a.At e n

theorem localEnough (base : a.Warrant b dep s)
    (bound : ∀ n, a.required s n → closed n) : a.Robust closed b dep s := by
  apply (a.complete closed b dep s).mpr
  apply transfer b dep s _ ((a.parents b dep s).mp base)
  rintro _ e l (p|⟨n,t,q⟩)
  · exact p
  · exact (q (bound n ⟨e,l,t⟩)).elim

-- Each selected item has another with a reported cause and all possible
-- roles of the other are provably separate from all its roles.
def Neighbor := ∀ e, s e → ∃ f, s f ∧ (∃ j, a.lost j f) ∧
  ∀ i r, dep e i → dep f r → b.Barrier i r

theorem requiredOnly (other : a.Neighbor b dep s)
    (safe : a.Robust closed b dep s) : ∀ n, a.required s n → closed n := by
  rintro n ⟨e,h,p⟩
  apply Classical.byContradiction
  intro v
  obtain ⟨f,u,⟨j,l⟩,sep⟩ := other e h
  obtain ⟨z,g,q⟩ := (a.complete closed b dep s).mp safe j
  obtain ⟨i,d,c⟩ := q e h (.inr ⟨n,p,v⟩)
  obtain ⟨r,vf,cf⟩ := q f u (.inl l)
  obtain ⟨x,y,t,w,l'⟩ := sep i r d vf
  have cx := g.1 i x t c
  have cy := g.1 r y w cf
  rcases l' with m|m
  · exact g.2 x y m cx cy
  · exact g.2 y x m cy cx

theorem leastFrontier (other : a.Neighbor b dep s) :
    a.Robust closed b dep s ↔ a.Warrant b dep s ∧ ∀ n, a.required s n → closed n :=
  ⟨fun safe => ⟨safe _ (a.actual closed),a.requiredOnly closed b dep s other safe⟩,
   fun h => a.localEnough closed b dep s h.1 h.2⟩

theorem minimum (other : a.Neighbor b dep s) (base : a.Warrant b dep s) :
    a.Robust (a.required s) b dep s ∧
    ∀ c, a.Robust c b dep s → ∀ n, a.required s n → c n :=
  ⟨a.localEnough _ b dep s base (fun _ p => p),
   fun c => a.requiredOnly c b dep s other⟩
end S6.Trail

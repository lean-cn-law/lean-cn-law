import PeerC62
/-!
Sharp criterion for the two-way split, without a rectangularity or independence
assumption on families of admissible interpretation pools. Necessity already
appears with a single yes/no question. No finite syntax is assumed.
-/
namespace Isolation62
open PeerC62
variable {W G : Type}
def Visible (A : (W → Prop) → Prop) (p : W → Prop) (w : W) :=
  p w ∧ ∃ X, A X ∧ X w
def Live (A : (W → Prop) → Prop) (p : W → Prop) := ∃ X, A X ∧ Hit X p
def AllLive (A : (W → Prop) → Prop) (p : W → Prop) := ∀ X, A X → Hit X p
def Alone (A : (W → Prop) → Prop) (p : W → Prop) (w : W) :=
  ∃ X, A X ∧ X w ∧ ∀ v, X v → p v → v = w
def Isolates (A : (W → Prop) → Prop) (p : W → Prop) :=
  ∀ w, Visible A p w → Alone A p w
def Criterion (A : (W → Prop) → Prop) (p : W → Prop) :=
  AllLive A p ∨ Isolates A p

def Exact (X p : W → Prop) (q : G → W → Prop) (o : G → Prop) :=
  ∀ g, o g ↔ Hit X (fun w => p w ∧ q g w)
def Prior (A : (W → Prop) → Prop) (p : W → Prop) (q : G → W → Prop) (o : G → Prop) :=
  ∀ X, A X → Hit X p ∧ Exact X p q o
def Seen (A : (W → Prop) → Prop) (p : W → Prop) (q : G → W → Prop) (o : G → Prop) :=
  Live A p ∧ ∀ X, A X → Hit X p → Exact X p q o
def Point (A : (W → Prop) → Prop) (p : W → Prop) (q : G → W → Prop) (o : G → Prop) :=
  Live A p ∧ ∀ w, Visible A p w → ∀ g, o g ↔ q g w

variable {A : (W → Prop) → Prop} {p : W → Prop}

theorem split (existsPool : ∃ X, A X) (c : Criterion A p) (q : G → W → Prop) (o : G → Prop) :
    Seen A p q o ↔ Prior A p q o ∨ Point A p q o := by
  constructor
  · intro h
    rcases c with live|one
    · exact .inl (fun X x => ⟨live X x,h.2 X x (live X x)⟩)
    right
    refine ⟨h.1,fun w hw g => ?_⟩
    obtain ⟨X,x,z,only⟩ := one w hw
    have eq := h.2 X x ⟨w,z,hw.1⟩ g
    constructor
    · intro a
      obtain ⟨y,hy,py,s⟩ := eq.mp a
      exact (only y hy py) ▸ s
    · exact fun u => eq.mpr ⟨w,z,hw.1,u⟩
  · rintro (pr|pt)
    · obtain ⟨X,x⟩ := existsPool
      exact ⟨⟨X,x,(pr X x).1⟩,fun Y y _ => (pr Y y).2⟩
    · refine ⟨pt.1,?_⟩
      rintro X x ⟨w,z,h⟩ g
      constructor
      · exact fun a => ⟨w,z,h,(pt.2 w ⟨h,X,x,z⟩ g).mp a⟩
      · rintro ⟨v,hv,pv,qv⟩
        exact (pt.2 v ⟨pv,X,x,hv⟩ g).mpr qv

/-- If w cannot survive alone then every live pool contains another survivor.
Use the distinguishing question 'is there a survivor different from w?'. -/
theorem sharp (existsPool : ∃ X, A X) :
    Criterion A p ↔ ∀ q : Unit → W → Prop,
      Seen A p q (fun _ => True) →
      Prior A p q (fun _ => True) ∨ Point A p q (fun _ => True) := by
  constructor
  · exact fun c q => (split existsPool c q _).mp
  · intro h
    by_cases a : AllLive A p
    · exact .inl a
    refine .inr (fun w hw => ?_)
    apply Classical.byContradiction
    intro no
    let q : Unit → W → Prop := fun _ v => v ≠ w
    have seen : Seen A p q (fun _ => True) := by
      obtain ⟨pw,X,x,z⟩ := hw
      refine ⟨⟨X,x,w,z,pw⟩,fun Y y live _ => ⟨fun _ => ?_,fun _ => trivial⟩⟩
      apply Classical.byContradiction
      intro miss
      have forced : ∀ v, Y v → p v → v = w := fun v yv pv =>
        Classical.byContradiction (fun go => miss ⟨v,yv,pv,go⟩)
      obtain ⟨t,yt,pt⟩ := live
      exact no ⟨Y,y,(forced t yt pt) ▸ yt,forced⟩
    rcases h q seen with pr|pt
    · exact a (fun X x => (pr X x).1)
    · exact ((pt.2 w hw ()).mp trivial) rfl

/-- When the pool family is the bracket plus existential records, any world
can be added to a pool with no survivors. This yields exactly one survivor. -/
theorem bracket {I : Type} {L U : W → Prop} {F : I → W → Prop}
    (p : W → Prop) : Criterion (Fits L U F) p := by
  by_cases a : AllLive (Fits L U F) p
  · exact .inl a
  have none : ∃ X, Fits L U F X ∧ ¬Hit X p := by
    apply Classical.byContradiction
    exact fun h => a (fun X x => Classical.byContradiction (fun n => h ⟨X,x,n⟩))
  obtain ⟨X,x,empty⟩ := none
  right
  rintro w ⟨_,Y,y,v⟩
  let Z := fun t => X t ∨ t = w
  have m : Fits L U F Z := by
    refine ⟨fun t l => .inl (x.1 _ l),?_,?_⟩
    · rintro t (t'|rfl)
      · exact x.2.1 t t'
      · exact y.2.1 _ v
    · intro i
      obtain ⟨u,ux,r⟩ := x.2.2 i
      exact ⟨u,.inl ux,r⟩
  exact ⟨Z,m,.inr rfl,fun t z h => z.resolve_left (fun xt => empty ⟨t,xt,h⟩)⟩

/-- A mandatory pair and a disjoint alternative. Each admissible pool is nonempty. -/
def two (X : Option Bool → Prop) := X = (· = none) ∨ X = (· ≠ none)
def keep (w : Option Bool) := w ≠ none
theorem coupled : ¬Criterion two keep := by
  rintro (h|h)
  · obtain ⟨w,n,r⟩ := h (· = none) (.inl rfl)
    exact r n
  · obtain ⟨X,hx,x,only⟩ :=
      h (some true) ⟨by simp [keep],(· ≠ none),.inr rfl,by simp⟩
    rcases hx with rfl|rfl
    · cases x
    · have bad : some false = some true := only (some false) (by simp) (by simp [keep])
      cases bad

end Isolation62

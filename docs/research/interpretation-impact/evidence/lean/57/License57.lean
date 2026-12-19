import Saturate57
namespace License57
open Cells57 Grammar57
abbrev Reading := Nat → Prop
variable {cuts : List Nat} (l : List (Rule cuts))
def HasRoom (ts : List Nat) (law : Reading → Prop) :=
  ∀ f, law f → ∃ r : Rule ts, f = evalAt r
def selected (flag : List Bool → Prop) (f : Reading) :=
  ∃ q, q ∈ l ∧ flag (code q) ∧ evalAt q = f
def Between (yes no : List Bool → Prop) (law : Reading → Prop) :=
  (∀ q, q ∈ l → yes (code q) → law (evalAt q)) ∧
  (∀ q, q ∈ l → no (code q) → ¬law (evalAt q))

theorem represented (certified : Seal l) (law : Reading → Prop) (basis : HasRoom cuts law)
    (f : Reading) (a : law f) : ∃ q, q ∈ l ∧ evalAt q = f := by
  obtain ⟨r,e⟩ := basis f a
  obtain ⟨q,m,w⟩ := (hasMeaning l r).mp ((check l).mp certified r)
  exact ⟨q,m,w.symm.trans e.symm⟩

theorem decideAll (certified : Seal l) (law : Reading → Prop) (flag : List Bool → Prop) :
    selected l flag = law ↔ HasRoom cuts law ∧
      ∀ q, q ∈ l → (flag (code q) ↔ law (evalAt q)) := by
  constructor
  · intro eq
    subst law
    constructor
    · rintro f ⟨q,_,_,e⟩
      exact ⟨q,e.symm⟩
    · intro q m
      constructor
      · exact fun a => ⟨q,m,a,rfl⟩
      · rintro ⟨p,_,g,v⟩
        exact ((sameCode p q).mpr v) ▸ g
  · rintro ⟨basis,cert⟩
    funext f
    apply propext
    constructor
    · rintro ⟨q,m,g,rfl⟩
      exact (cert q m).mp g
    · intro a
      obtain ⟨q,m,e⟩ := represented l certified law basis f a
      exact ⟨q,m,(cert q m).mpr (e.symm ▸ a),e⟩

theorem bracket (certified : Seal l) (law : Reading → Prop) (basis : HasRoom cuts law)
    (yes no : List Bool → Prop) (e : Between l yes no law) (f : Reading) :
    (selected l yes f → law f) ∧ (law f → selected l (fun s => ¬no s) f) := by
  constructor
  · rintro ⟨q,m,a,rfl⟩
    exact e.1 q m a
  · intro a
    obtain ⟨q,m,g⟩ := represented l certified law basis f a
    exact ⟨q,m,fun bad => e.2 q m bad (g.symm ▸ a),g⟩

theorem bothRealizable (yes no flag : List Bool → Prop)
    (bounds : ∀ q, q ∈ l → (yes (code q) → flag (code q)) ∧ (flag (code q) → ¬no (code q))) :
    HasRoom cuts (selected l flag) ∧ Between l yes no (selected l flag) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨q,_,_,e⟩
    exact ⟨q,e.symm⟩
  · exact fun q m y => ⟨q,m,(bounds q m).1 y,rfl⟩
  · rintro q m n ⟨p,_,a,w⟩
    exact (bounds q m).2 (((sameCode _ _).mpr w) ▸ a) n

-- Tightness is relative to independent row labels. No other cross-row restrictions.
theorem unresolved (yes no : List Bool → Prop)
    (consistent : ∀ q, q ∈ l → yes (code q) → ¬no (code q))
    (p : Rule cuts) (mp : p ∈ l) (ny : ¬yes (code p)) (nn : ¬no (code p)) :
    ∃ a b, HasRoom cuts a ∧ Between l yes no a ∧ HasRoom cuts b ∧ Between l yes no b ∧
      ¬a (evalAt p) ∧ b (evalAt p) := by
  have ha := bothRealizable l yes no yes fun q m => ⟨id,consistent q m⟩
  have hb := bothRealizable l yes no (fun s => ¬no s) fun q m => ⟨consistent q m,id⟩
  refine ⟨_,_,ha.1,ha.2,hb.1,hb.2,?_,p,mp,nn,rfl⟩
  rintro ⟨q,_,y,e⟩
  exact ny (((sameCode q p).mpr e) ▸ y)

-- A rule outside the registered cuts agrees at every old representative.
def primary (x : Nat) := 10 ≤ x ∧ x ≤ 20
def exception17 (x : Nat) := primary x ∧ x ≠ 17
theorem blind : (∀ x, x ∈ 0::points [10,20] → (primary x ↔ exception17 x)) ∧
    primary 17 ∧ ¬exception17 17 ∧ ¬∃ r : Rule [10,20], evalAt r = exception17 := by
  refine ⟨?_,by unfold primary; omega,by unfold exception17; omega,?_⟩
  · intro x h
    simp [points] at h
    unfold exception17
    exact ⟨fun a => ⟨a,by omega⟩,fun a => a.1⟩
  · rintro ⟨r,e⟩
    have k : key [10,20] 11 = key [10,20] 17 := by
      funext t
      obtain ⟨t,h⟩ := t
      simp at h
      rcases h with rfl | rfl <;> simp [key]
    have eq := structural r 11 17 k
    rw [e] at eq
    have x : exception17 11 := by unfold exception17 primary; omega
    have z : ¬exception17 17 := by unfold exception17; omega
    exact z (Eq.mp eq x)

theorem repaired : ∃ r : Rule [10,17,20], evalAt r = exception17 := by
  let a : Cut [10,17,20] := ⟨10,by simp⟩
  let b : Cut [10,17,20] := ⟨17,by simp⟩
  let c : Cut [10,17,20] := ⟨20,by simp⟩
  refine ⟨.except (.conj (.ge a) (.le c)) (.conj (.ge b) (.le b)),?_⟩
  funext x
  apply propext
  simp only [evalAt,a,b,c,exception17,primary]
  omega
end License57
#print axioms License57.represented
#print axioms License57.decideAll
#print axioms License57.bracket
#print axioms License57.bothRealizable
#print axioms License57.unresolved
#print axioms License57.blind
#print axioms License57.repaired

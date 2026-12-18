namespace Audit34
open Law34 Delta34 Cuts34 CnLaw.Interpretation.NodeObservation
def agrees (v : Option Bool) (x : Bool) := v = none ∨ v = some x
def hi (v : Option Bool) := v.getD true
theorem hiMatches (v : Option Bool) : agrees v (hi v) := by
  cases v <;> simp [agrees,hi]
theorem hiFalse (v : Option Bool) : hi v = false ↔ v = some false := by
  cases v <;> simp [hi]
def Safe (a b c d : Option Bool) :=
  ∀ x y z w : Bool, agrees a x → agrees b y → agrees c z → agrees d w →
    passes16 x y z w = flat x y (z || w)
theorem safeExact (a b c d : Option Bool) :
    Safe a b c d ↔ a = some false ∨ (c = some false ∧ d = some false) := by
  constructor
  · intro h
    have e := h _ _ _ _ (hiMatches a) (hiMatches b) (hiMatches c) (hiMatches d)
    have n : ¬ (hi a = true ∧ (hi c || hi d) = true) :=
      fun q => (collapse ..).mpr q e
    rw [←hiFalse,←hiFalse,←hiFalse]
    cases ha : hi a <;> cases hc : hi c <;> cases hd : hi d <;> simp_all
  · intro h x y z w ax _ cz dw
    apply Classical.byContradiction
    intro ne
    obtain ⟨px,v⟩ := (collapse x y (z || w)).mp ne
    rcases h with ha|⟨hc,hd⟩
    · simp [agrees,ha,px] at ax
    · simp [agrees,hc] at cz
      simp [agrees,hd] at dw
      simp [cz,dw] at v

def inv (x : Option Bool) := x.map (!·)
def first (a b c d : Option Bool) :=
  andKnown a (inv (andKnown b (inv (orKnown c d))))
def second (a b c d : Option Bool) :=
  andKnown (andKnown a (inv b)) (inv (orKnown c d))
theorem nonePair :
    first (some true) none none (some false) = none ∧
    second (some true) none none (some false) = none ∧
    ¬ Safe (some true) none none (some false) := by
  rw [safeExact]
  decide
theorem alwaysChange (a b c d : Option Bool) :
    (∀ x y z w : Bool, agrees a x → agrees b y → agrees c z → agrees d w →
      passes16 x y z w ≠ flat x y (z || w)) ↔
      a = some true ∧ (c = some true ∨ d = some true) := by
  have fit (e : Option Bool) : agrees e (e.getD false) := by cases e <;> simp [agrees]
  constructor
  · intro h
    have t := (collapse ..).mp (h _ _ _ _ (fit a) (fit b) (fit c) (fit d))
    have get (e : Option Bool) : e.getD false = true ↔ e = some true := by
      cases e <;> simp
    simpa only [Bool.or_eq_true,get] using t
  · rintro ⟨ha,h⟩ x y z w ax _ cz dw
    apply (collapse x y (z || w)).mpr
    simp [agrees,ha] at ax
    refine ⟨ax,?_⟩
    rcases h with hc|hd
    · simp [agrees,hc] at cz
      simp [cz]
    · simp [agrees,hd] at dw
      simp [dw]
def inner (r a i g : Bool) : Cut := ([],[.guard r,.guard a,.guard (!i),.guard (!g)])
def outer (r a i g : Bool) : Cut := ([.guard r],[.guard a,.guard (!i),.guard (!g)])
theorem attached (v r a i g : Bool) :
    place (inner r a i g) v = narrow v r a i g ∧
    place (outer r a i g) v = wide v r a i g := by
  cases v <;> cases r <;> cases a <;> cases i <;> cases g <;> decide
theorem sameSpine (r a i g : Bool) :
    let cs := [Gate.guard r,.guard a,.guard (!i),.guard (!g)]
    inner r a i g ∈ splits cs ∧ outer r a i g ∈ splits cs :=
  ⟨(full _ _ _).mpr rfl,(full _ _ _).mpr rfl⟩
def enc : Option Bool → String
  | none => "*"
  | some true => "1"
  | some false => "0"
def projections := Rows34.os.flatMap fun a => Rows34.os.flatMap fun b =>
  Rows34.os.flatMap fun c => Rows34.os.map fun d =>
    enc (first a b c d) ++ enc (second a b c d)
#eval Rows34.bundle "projections" projections
end Audit34

#print axioms Audit34.hiMatches
#print axioms Audit34.hiFalse
#print axioms Audit34.safeExact
#print axioms Audit34.nonePair
#print axioms Audit34.alwaysChange
#print axioms Audit34.attached
#print axioms Audit34.sameSpine

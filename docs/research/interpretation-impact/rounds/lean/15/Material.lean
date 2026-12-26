namespace Material
open Observation Minimum
variable {I X V Y E : Type}

-- One observation record may support more than one formal fact assignment.
def Outcomes (P : X → Prop) (link : E → X → Prop) (out : X → Y) (e : E) (q : Y) :=
  ∃ x, P x ∧ link e x ∧ out x = q

theorem liftCert (P : X → Prop) (read : X → I → V) (out : X → Y)
    (link : E → X → Prop) (e : E) (x : X) (s : Scope I)
    (v : Valid P read out x s) (ex : ∃ y, P y ∧ link e y)
    (common : ∀ y, P y → link e y → ∀ i, s i → read x i = read y i) :
    ∀ q, Outcomes P link out e q ↔ q = out x := by
  intro q
  constructor
  · rintro ⟨y,py,h,rfl⟩
    exact (v.2 y py (common y py h)).symm
  · intro h
    obtain ⟨y,py,hy⟩ := ex
    exact ⟨y,py,hy,(v.2 y py (common y py hy)).symm.trans h.symm⟩

-- Exact evidence need not support a single common set of field values.
theorem singletonIff (P : X → Prop) (link : E → X → Prop) (out : X → Y) (e : E) (a : Y) :
    (∀ q, Outcomes P link out e q ↔ q = a) ↔
      (∃ x, P x ∧ link e x) ∧ (∀ y, P y → link e y → out y = a) := by
  constructor
  · intro h
    obtain ⟨x,px,hx,_⟩ := (h a).mpr rfl
    exact ⟨⟨x,px,hx⟩,fun y py hy => (h _).mp ⟨y,py,hy,rfl⟩⟩
  · rintro ⟨⟨x,px,hx⟩,same⟩ q
    constructor
    · rintro ⟨y,py,hy,rfl⟩
      exact same y py hy
    · intro h
      exact ⟨x,px,hx,(same x px hx).trans h.symm⟩

-- If even all available materials identify two conflicting worlds, no subset suffices.
theorem indistinguishable (P : X → Prop) (read : X → I → V) (out : X → Y)
    (x y : X) (py : P y) (same : ∀ i, read x i = read y i) (d : out x ≠ out y) :
    ¬∃ s, Valid P read out x s := by
  rintro ⟨s,v⟩
  exact d (v.2 y py (fun i _ => same i))

-- A post-reveal abstraction. The input token contains no legally assessed duration.
open CnLaw.Semantics.BridePriceRules
def state (lived : Bool) : Scope15.B.Facts :=
  fun i => match i with | .lives => lived | _ => false
def raw (_ : Bool) (_ : Unit) := true
theorem noLexicalShortcut :
    ¬∃ s, Valid (fun _ => True) raw (fun b => Scope15.B.eval (state b)) true s :=
  indistinguishable _ _ _ true false trivial (fun _ => rfl) (by decide)
theorem twoFeasible (q : ReturnDisposition) :
    Outcomes (fun _ => True) (fun (_ : Unit) (_ : Bool) => True)
      (fun b => Scope15.B.eval (state b)) () q ↔
      q = .returnSupported ∨ q = .discretionaryWhetherAndProportion := by
  constructor
  · rintro ⟨b,_,_,rfl⟩
    cases b
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨false,trivial,trivial,rfl⟩
    · exact ⟨true,trivial,trivial,rfl⟩
end Material

#print axioms Material.liftCert
#print axioms Material.singletonIff
#print axioms Material.indistinguishable
#print axioms Material.noLexicalShortcut
#print axioms Material.twoFeasible

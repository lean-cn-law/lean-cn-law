import AllSeven
/- Documentary contrast, added after inspecting the real pages. It is
   not a legal ruling or an attribution of any fact to a named supplier.
   "not positive" is negation of the exact requested target. For an
   option-valued rule, it is not the same as a decision of some false. -/
namespace S7.Page
open RuleGauge.Party RuleGauge.Route
variable {W : Type} (D A B : W → Prop)
def spectrum := (∃ w, D w ∧ A w) ∧ (∃ w, D w ∧ ¬A w)
def sameOutput :=
  ((∃ w, D w ∧ A w) ↔ (∃ w, D w ∧ B w)) ∧
  ((∃ w, D w ∧ ¬A w) ↔ (∃ w, D w ∧ ¬B w))
def shifts := ∃ w, D w ∧ ¬A w ∧ B w

-- When A implies B, loss of a distinction is completely characterised.
-- Nonempty D is separately required to claim an actual stable answer.
theorem comparison (weak : ∀ w, D w → A w → B w) :
    sameOutput D A B ↔
       (¬shifts D A B ∨ ((∃ w, D w ∧ A w) ∧ (∃ w, D w ∧ ¬B w))) := by
  constructor
  · intro h
    by_cases moved : shifts D A B
    · obtain ⟨w,d,x,y⟩ := moved
      exact .inr ⟨h.1.mpr ⟨w,d,y⟩,h.2.mp ⟨w,d,x⟩⟩
    · exact .inl moved
  · rintro (no|⟨positive,negative⟩)
    · have eq : ∀ w, D w → (A w ↔ B w) := by
        intro w d
        exact ⟨weak w d,fun t => Classical.byContradiction fun z => no ⟨w,d,z,t⟩⟩
      exact ⟨⟨fun ⟨w,d,t⟩ => ⟨w,d,(eq w d).mp t⟩,fun ⟨w,d,t⟩ => ⟨w,d,(eq w d).mpr t⟩⟩,
        ⟨fun ⟨w,d,t⟩ => ⟨w,d,fun b => t ((eq w d).mpr b)⟩,
        fun ⟨w,d,t⟩ => ⟨w,d,fun a => t ((eq w d).mp a)⟩⟩⟩
    · exact ⟨⟨fun ⟨w,d,t⟩ => ⟨w,d,weak w d t⟩,fun _ => positive⟩,
        ⟨fun _ => negative,fun ⟨w,d,t⟩ => ⟨w,d,fun a => t (weak w d a)⟩⟩⟩

-- A hidden point change needs THREE different states.
theorem atLeastThree (weak : ∀ w, D w → A w → B w)
    (change : shifts D A B) (equal : sameOutput D A B) :
    ∃ x y z, D x ∧ D y ∧ D z ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      A x ∧ (¬A y ∧ B y) ∧ ¬B z := by
  obtain ⟨⟨x,dx,ax⟩,⟨z,dz,nz⟩⟩ :=
    ((comparison D A B weak).mp equal).resolve_left (fun f => f change)
  obtain ⟨y,dy,ny,byy⟩ := change
  refine ⟨x,y,z,dx,dy,dz,?_,?_,?_,ax,⟨ny,byy⟩,nz⟩
  · rintro rfl; exact ny ax
  · rintro rfl; exact nz byy
  · rintro rfl; exact nz (weak _ dx ax)

def both (u : Bool × Bool) := u.1 = true ∧ u.2 = true
def either (u : Bool × Bool) := u.1 = true ∨ u.2 = true
def trio (u : Bool × Bool) := u = (true,true) ∨ u = (false,true) ∨ u = (false,false)
theorem threeSuffice : sameOutput trio both either ∧ shifts trio both either := by
  refine ⟨(comparison _ _ _ (fun _ _ h => .inl h.1)).mpr (.inr ?_),?_⟩
  · exact ⟨⟨(true,true),.inl rfl,rfl,rfl⟩,
      ⟨(false,false),.inr (.inr rfl),by simp [either]⟩⟩
  · exact ⟨(false,true),.inr (.inl rfl),by simp [both],.inr rfl⟩

theorem flip (mask x y : Bool) :
    (mask && (x && y)) ≠ (mask && (x || y)) ↔ mask = true ∧ x ≠ y := by
  cases mask <;> cases x <;> cases y <;> decide

-- A substitution can change the local rule. ADDING it to the independent
-- upstream gate preserves the full option, including unresolved cases.
def pair (s : Supplier) := (s.tax,s.insurance)
theorem supplies (s : Supplier) (anchor : Nat) (rs : List RuleGauge.Party.Record)
    (h : qualifiedAt s anchor rs = some true) : both (pair s) := by
  obtain ⟨_,_,_,_,_,t,i,_⟩ := (qualified_iff ..).mp h
  exact ⟨t,i⟩

def screen (p : Bool × Bool → Prop) [DecidablePred p] (s : Supplier)
    (anchor : Nat) (rs : List RuleGauge.Party.Record) : Option Bool :=
  if p (pair s) then qualifiedAt s anchor rs else some false

theorem upstream (s : Supplier) (anchor : Nat) (rs : List RuleGauge.Party.Record)
    (p : Bool × Bool → Prop) [DecidablePred p] (ok : ∀ u, both u → p u) :
    screen p s anchor rs = qualifiedAt s anchor rs := by
  unfold screen
  split
  · rfl
  · rename_i h
    have z : baseQualified s anchor = false := by
      cases v : baseQualified s anchor with
      | false => rfl
      | true =>
        -- Empty records are a logical probe of baseQualified only.
        -- No case record is replaced, and rs above remains arbitrary.
        have yes : qualifiedAt s anchor [] = some true := by
          simp [qualifiedAt,v,recordStatus,cleanRecord]
        exact (h (ok _ (supplies _ _ _ yes))).elim
    simp [qualifiedAt,z]

theorem sameGate [DecidablePred both] [DecidablePred either]
    (s : Supplier) (anchor : Nat) (rs : List RuleGauge.Party.Record) :
    screen both s anchor rs = screen either s anchor rs := by
  rw [upstream _ _ _ _ (fun _ a => a),upstream _ _ _ _ (fun _ a => .inl a.1)]

-- A statement can be identical even at two model inputs with different
-- answers. Keep independent checks and hypothetical costs out of the form.
theorem sameForm :
    let s := Haikou.ready
    let t := {s with tax := false}
    either (pair t) ∧ ¬both (pair t) ∧
    admittedAt s 20241211 [] (Haikou.forms true true true) true true = some true ∧
    admittedAt t 20241211 [] (Haikou.forms true true true) true true = some false :=
  ⟨.inr rfl,fun x => Bool.noConfusion x.1,
     Haikou.equalFormsOppositeInputs.2.1,Haikou.equalFormsOppositeInputs.2.2.1⟩

variable {E : Type} (x y : E → Prop)
def together : S7.System E := ⟨fun q => q = x ∨ q = y⟩
def anyOne : S7.System E := ⟨fun q => q = fun e => x e ∨ y e⟩
theorem andProof (s : E → Prop) :
    (together x y).safe s ↔ System.hit s x ∧ System.hit s y := by
  refine ⟨fun h => ⟨h _ (.inl rfl),h _ (.inr rfl)⟩,?_⟩
  rintro h q g
  rcases g with rfl|rfl
  · exact h.1
  · exact h.2
theorem orProof (s : E → Prop) :
    (anyOne x y).safe s ↔ System.hit s x ∨ System.hit s y := by
  constructor
  · intro h
    obtain ⟨e,i,u|u⟩ := h _ rfl
    · exact .inl ⟨e,i,u⟩
    · exact .inr ⟨e,i,u⟩
  · intro h q g
    change q = fun e => x e ∨ y e at g
    subst q
    rcases h with ⟨e,i,u⟩|⟨e,i,u⟩
    · exact ⟨e,i,.inl u⟩
    · exact ⟨e,i,.inr u⟩
theorem carryBack :
    (anyOne x y).covers (together x y) ↔ x = y := by
  constructor
  · intro h
    apply funext
    intro e
    apply propext
    have a := (System.universal _ _).mpr h (· = e)
    rw [andProof,orProof] at a
    exact ⟨fun p => by
      obtain ⟨i,rfl,t⟩ := (a (.inl ⟨e,rfl,p⟩)).2
      exact t,fun p => by
      obtain ⟨i,rfl,t⟩ := (a (.inr ⟨e,rfl,p⟩)).1
      exact t⟩
  · rintro rfl
    apply (System.universal _ _).mp
    intro s
    rw [andProof,orProof]; simp

theorem carryForward : (together x y).covers (anyOne x y) := by
  apply (System.universal _ _).mp
  intro s
  rw [andProof,orProof]
  exact fun h => .inl h.1
end S7.Page

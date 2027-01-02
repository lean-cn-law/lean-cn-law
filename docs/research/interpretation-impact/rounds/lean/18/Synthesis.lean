namespace Synthesis18
variable {F W : Type}
inductive Expr (F : Type) where
  | top | bottom | atom (a : F) | both (p q : Expr F) | either (p q : Expr F)
def eval (v : W → F → Bool) (x : W) : Expr F → Bool
  | .top => true
  | .bottom => false
  | .atom a => v x a
  | .both p q => eval v x p && eval v x q
  | .either p q => eval v x p || eval v x q
def below (v : W → F → Bool) (x y : W) := ∀ a, v x a = true → v y a = true
def grows (v : W → F → Bool) (D : W → Prop) (t : W → Bool) :=
  ∀ x y, D x → D y → below v x y → t x = true → t y = true
theorem preserve (v : W → F → Bool) (x y : W) (h : below v x y) (e : Expr F) :
    eval v x e = true → eval v y e = true := by
  induction e with
  | top => simp [eval]
  | bottom => simp [eval]
  | atom a => exact h a
  | both p q i j => simp only [eval,Bool.and_eq_true]; exact fun z => ⟨i z.1,j z.2⟩
  | either p q i j => simp only [eval,Bool.or_eq_true]; exact fun z => z.imp i j

def clause (v : W → F → Bool) (x : W) : List F → Expr F
  | [] => .top
  | a::as => if v x a then .both (.atom a) (clause v x as) else clause v x as
def synth (v : W → F → Bool) (fs : List F) (t : W → Bool) : List W → Expr F
  | [] => .bottom
  | x::xs => if t x then .either (clause v x fs) (synth v fs t xs) else synth v fs t xs
theorem clauseIff (v : W → F → Bool) (x y : W) (fs : List F) :
    eval v y (clause v x fs) = true ↔ ∀ a ∈ fs, v x a = true → v y a = true := by
  induction fs with
  | nil => simp [clause,eval]
  | cons a t ih => cases z : v x a <;> simp [clause,z,eval,ih]
theorem synthIff (v : W → F → Bool) (fs : List F) (covers : ∀ a, a ∈ fs)
    (t : W → Bool) (xs : List W) (y : W) :
    eval v y (synth v fs t xs) = true ↔ ∃ x ∈ xs, t x = true ∧ below v x y := by
  have one (x : W) : eval v y (clause v x fs) = true ↔ below v x y :=
    (clauseIff _ _ _ _).trans ⟨fun f a => f a (covers a),fun f a _ => f a⟩
  induction xs with
  | nil => simp [synth,eval]
  | cons x xs ih => cases z : t x <;> simp [synth,z,eval,ih,one]
theorem expressible (v : W → F → Bool) (fs : List F) (covers : ∀ a, a ∈ fs)
    (t : W → Bool) (xs : List W) :
    (∃ e, ∀ x ∈ xs, eval v x e = t x) ↔ grows v (fun x => x ∈ xs) t := by
  constructor
  · rintro ⟨e,good⟩ x y xx yy rel
    rw [←good x xx,←good y yy]
    exact preserve v x y rel e
  · intro h
    refine ⟨synth v fs t xs,?_⟩
    intro y yy
    have eq : eval v y (synth v fs t xs) = true ↔ t y = true := by
      rw [synthIff v fs covers]
      exact ⟨fun ⟨x,xx,p,r⟩ => h x y xx yy r p,
        fun p => ⟨y,yy,p,fun _ e => e⟩⟩
    cases z : eval v y (synth v fs t xs) <;> cases u : t y <;> simp_all
theorem obstruction (v : W → F → Bool) (fs : List F) (covers : ∀ a, a ∈ fs)
    (t : W → Bool) (xs : List W) :
    (¬ ∃ e, ∀ x ∈ xs, eval v x e = t x) ↔
      ∃ x y, x ∈ xs ∧ y ∈ xs ∧ below v x y ∧ t x = true ∧ t y = false := by
  rw [expressible v fs covers]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro x y u w r p
    cases z : t y
    · exact False.elim (no ⟨x,y,u,w,r,p,z⟩)
    · rfl
  · rintro ⟨x,y,u,w,r,p,q⟩ h
    have a := h x y u w r p
    simp [q] at a
end Synthesis18

#print axioms Synthesis18.preserve
#print axioms Synthesis18.clauseIff
#print axioms Synthesis18.synthIff
#print axioms Synthesis18.expressible
#print axioms Synthesis18.obstruction
